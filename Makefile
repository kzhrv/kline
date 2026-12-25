CABAL       ?= cabal
CABAL_FLAGS ?=
INSTALL     ?= install

PREFIX      ?= /usr/local
DESTDIR     ?=
BINDIR      ?= $(PREFIX)/bin
DATADIR     ?= $(PREFIX)/share
DOCDIR      ?= $(DATADIR)/doc/kline
MANDIR      ?= $(DATADIR)/man/man1
LICENSEDIR  ?= $(DATADIR)/licenses/kline

EXAMPLES    := $(wildcard examples/*.kl)

ifneq ($(SKIP_BUILD),1)
INSTALL_DEPS := build
endif

.PHONY: all build test check install install-local uninstall uninstall-local clean help

all: build

build:
	$(CABAL) build $(CABAL_FLAGS) all

test: build
	$(CABAL) test $(CABAL_FLAGS) --test-show-details=direct

check: test

install: $(INSTALL_DEPS)
	@bin="$$($(CABAL) list-bin $(CABAL_FLAGS) exe:kline 2>/dev/null || find dist-newstyle -type f -perm -111 -path '*/build/kline/kline' | head -n 1)"; \
	test -n "$$bin" -a -x "$$bin" || { echo "error: kline binary not found; run 'make build' first" >&2; exit 1; }; \
	$(INSTALL) -Dm755 "$$bin" "$(DESTDIR)$(BINDIR)/kline"
	$(INSTALL) -Dm644 LICENSE     "$(DESTDIR)$(LICENSEDIR)/LICENSE"
	$(INSTALL) -Dm644 README.md   "$(DESTDIR)$(DOCDIR)/README.md"
	$(INSTALL) -Dm644 PRIMER.md   "$(DESTDIR)$(DOCDIR)/PRIMER.md"
	$(INSTALL) -Dm644 doc/kline.1 "$(DESTDIR)$(MANDIR)/kline.1"
	@for f in $(EXAMPLES); do \
		$(INSTALL) -Dm644 "$$f" "$(DESTDIR)$(DOCDIR)/$$f"; \
	done

install-local:
	$(MAKE) install PREFIX="$(HOME)/.local" DESTDIR=""

uninstall:
	rm -f "$(DESTDIR)$(BINDIR)/kline"
	rm -f "$(DESTDIR)$(MANDIR)/kline.1"
	rm -f "$(DESTDIR)$(LICENSEDIR)/LICENSE"
	rm -f "$(DESTDIR)$(DOCDIR)/README.md" "$(DESTDIR)$(DOCDIR)/PRIMER.md"
	@for f in $(EXAMPLES); do \
		rm -f "$(DESTDIR)$(DOCDIR)/$$f"; \
	done
	-rmdir "$(DESTDIR)$(DOCDIR)/examples" "$(DESTDIR)$(DOCDIR)" "$(DESTDIR)$(LICENSEDIR)" 2>/dev/null || true

uninstall-local:
	$(MAKE) uninstall PREFIX="$(HOME)/.local" DESTDIR=""

clean:
	rm -rf dist-newstyle .kbuild
	rm -f kline-*.pkg.tar.zst

help:
	@printf '%s\n' \
		'Targets:' \
		'  make [all|build]                Build library, kline binary, and test suite' \
		'  make test | check               Build and run the test suite' \
		'  make install                    Install binary, docs, examples, and license to $$(DESTDIR)$$(PREFIX)' \
		'  make install PREFIX=/usr        Install to a custom system prefix (add SKIP_BUILD=1 under sudo)' \
		'  make install-local              Install binary, docs, examples, and license to ~/.local' \
		'  make uninstall                  Remove installed files from $$(DESTDIR)$$(PREFIX)' \
		'  make uninstall-local            Remove installed files from ~/.local' \
		'  make clean                      Remove dist-newstyle, .kbuild, and built package archives'
