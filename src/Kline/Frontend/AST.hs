-- | Surface AST for @.kl@ scripts prior to static checking and lowering.
module Kline.Frontend.AST
  ( VarKind (..)
  , DefParam (..)
  , StrPart (..)
  , ValExpr (..)
  , ListExpr (..)
  , ArgExpr (..)
  , CondExpr (..)
  , MatchPat (..)
  , MatchArm (..)
  , LetRhs (..)
  , LetBinding (..)
  , Stmt (..)
  , Script (..)
  ) where

import Data.Map.Strict (Map)
import Data.Text (Text)
import Data.Word (Word64)
import System.Posix.Types (Fd, FileMode)

import Kline.Frontend.Meta (MetaVal)
import Kline.Frontend.Span (Located, Span)
import Kline.Types (Cap, CaptureOpts, LandlockRule, LockMode, NsKind, OpenMode, OpenOpts, RlimitKind, SeccompSpec, Sig)

data VarKind = KindScalar | KindList
  deriving (Eq, Show)

data DefParam = DefParam
  { dpSpan :: !Span
  , dpKind :: !VarKind
  , dpName :: !Text
  }
  deriving (Eq, Show)

data StrPart
  = PartLit !Text
  | PartVar !Text
  deriving (Eq, Show)

data ValExpr
  = ValLit !Text
  | ValVar !Text
  | ValInterp ![StrPart]
  | ValConcat ![ValExpr]
  deriving (Eq, Show)

data ListExpr
  = ListLit ![ArgExpr]
  | ListVar !Text
  deriving (Eq, Show)

data ArgExpr
  = ArgExprVal !(Located ValExpr)
  | ArgExprSplice !(Located ListExpr)
  deriving (Eq, Show)

data CondExpr
  = CondExprBlock ![Located Stmt]
  | CondExprEq !(Located ValExpr) !(Located ValExpr)
  | CondExprNeq !(Located ValExpr) !(Located ValExpr)
  | CondExprExists !(Located ValExpr)
  | CondExprIsFile !(Located ValExpr)
  | CondExprIsDir !(Located ValExpr)
  | CondExprNot !(Located CondExpr)
  deriving (Eq, Show)

data MatchPat
  = PatVals ![Located ValExpr]
  | PatWildcard
  deriving (Eq, Show)

data MatchArm = MatchArm
  { armSpan :: !Span
  , armPat  :: !MatchPat
  , armBody :: ![Located Stmt]
  }
  deriving (Eq, Show)

data LetRhs
  = RhsVal !(Located ValExpr)
  | RhsList !(Located ListExpr)
  | RhsEnvGet !Text !(Maybe (Located ValExpr)) !Bool -- ^ name, default?, take?
  | RhsCapture !CaptureOpts ![Located Stmt]
  | RhsReadStdin !Bool                               -- ^ chomp?
  | RhsGlob !(Located ValExpr) !Bool                 -- ^ pattern, allowEmpty?
  | RhsSplit !(Located ValExpr) !(Located ValExpr)   -- ^ delim, target
  | RhsMetaGet !Text                                 -- ^ static scalar from meta { ... }
  | RhsMetaList !Text                                -- ^ static list from meta { ... }
  | RhsCwd
  | RhsPid
  deriving (Eq, Show)

data LetBinding = LetBinding
  { bindName :: !(Located Text)
  , bindRhs  :: !(Located LetRhs)
  }
  deriving (Eq, Show)

data Stmt
  = StmtMeta !(Map Text (Located MetaVal))
  | StmtEntry !(Located Text) ![Located Stmt]
  | StmtInclude !(Located Text)
  | StmtDef !(Located Text) ![DefParam] ![Located Stmt]
  | StmtLet ![LetBinding]
    -- State combinators
  | StmtCd !(Located ValExpr)
  | StmtUmask !FileMode
  | StmtFsMkdir !(Located ValExpr) !FileMode
  | StmtFsWrite !(Located ValExpr) !(Located ValExpr) !FileMode !Bool
  | StmtEnvSet !Text !(Located ValExpr)
  | StmtEnvUnset !Text
  | StmtEnvClear ![Text]
  | StmtEnvLoad !(Located ValExpr) !Bool
  | StmtFdOpen !Fd !OpenMode !OpenOpts !(Located ValExpr)
  | StmtFdCopy !Fd !Fd
  | StmtFdMove !Fd !Fd
  | StmtFdSwap !Fd !Fd
  | StmtFdClose !Fd
  | StmtFdCloseFrom !Fd
  | StmtFdHeredoc !Fd !(Located ValExpr)
  | StmtFdLock !Fd !LockMode !Bool
  | StmtFdListenTcp !Fd !(Located ValExpr) !Int !Int
  | StmtFdListenUnix !Fd !(Located ValExpr) !Int
    -- Modern Linux sandboxing, namespaces & supervision
  | StmtNoNewPrivs
  | StmtLandlock ![LandlockRule (Located ValExpr)]
  | StmtRlimit ![(RlimitKind, Word64)]
  | StmtUidGid !(Located ValExpr) !(Located ValExpr)
  | StmtCapDrop ![Cap]
  | StmtSeccomp !(SeccompSpec (Located ValExpr))
  | StmtUnshare ![NsKind] !Bool
  | StmtHostname !(Located ValExpr)
  | StmtMountTmpfs !(Located ValExpr) !(Maybe Word64)
  | StmtMountBind !(Located ValExpr) !(Located ValExpr) !Bool
  | StmtMountSymlink !(Located ValExpr) !(Located ValExpr)
  | StmtPivotRoot !(Located ValExpr)
  | StmtMountRemountRo !(Located ValExpr)
  | StmtMountProc !(Located ValExpr)
  | StmtPdeathsig !Sig
  | StmtSubreaper
  | StmtCgroupEnter !(Located ValExpr)
  | StmtCgroupKill !(Located ValExpr)
    -- Control & delimited continuations
  | StmtGuard !Bool ![Located Stmt]
  | StmtRun !(Located ValExpr) ![ArgExpr]
  | StmtTry !(Maybe (Located Text)) ![Located Stmt]
  | StmtOr ![[Located Stmt]]
  | StmtIf !(Located CondExpr) ![Located Stmt] !(Maybe [Located Stmt])
  | StmtSplice !(Located CondExpr) ![Located Stmt] !(Maybe [Located Stmt])
  | StmtMatch !(Located ValExpr) ![MatchArm]
  | StmtSpliceMatch !(Located ValExpr) ![MatchArm]
  | StmtPipe !(Maybe (Located Text)) ![[Located Stmt]]
  | StmtSpawn !(Maybe (Located Text)) ![Located Stmt]
  | StmtWait !(Maybe (Located Text)) !(Located ValExpr)
  | StmtForList !(Located Text) !(Located ListExpr) !(Maybe Int) ![Located Stmt]
  | StmtForStdin !(Located Text) !(Located ValExpr) ![Located Stmt]
  | StmtEach !(Located Text) !(Located ListExpr) !(Maybe Int)
  | StmtEachLine !(Located Text) !(Located ValExpr)
  | StmtRepeat !(Maybe Int) ![Int] ![Located Stmt]
  | StmtDefer ![Located Stmt]
  | StmtTimeout !Int !Sig ![Located Stmt]
  | StmtTryExec ![Located Stmt]
  | StmtChain !(Located ValExpr) ![ArgExpr]
  | StmtExec !(Located ValExpr) ![ArgExpr]
  | StmtExit !Int
  | StmtBare !(Located ValExpr) ![ArgExpr]
  deriving (Eq, Show)

newtype Script = Script { scriptStmts :: [Located Stmt] }
  deriving (Eq, Show)
