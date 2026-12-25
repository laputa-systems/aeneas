#!/bin/sh
# Checks the owned-tool footer of the built `aeneas` help: printed once at the
# end of the primary `-help`/`--help` output, on stdout, with exit code 0, and
# absent from `-version` and from usage errors.
#
# Usage: AENEAS_EXE=path/to/aeneas sh tests/help/check-help.sh
set -eu

exe=${AENEAS_EXE:-bin/aeneas}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/aeneas-help.XXXXXX")
cleanup() { rm -rf "$tmp"; }
trap cleanup EXIT
trap 'cleanup; exit 130' INT
trap 'cleanup; exit 143' TERM

maintainer='Maintained by Joshua Li: https://github.com/laputa-systems/aeneas'
last='Procedure: https://github.com/joshuarli/usr/blob/main/dotfiles/base/.agents/instructions/owned-tools.md'

fail() {
  echo "check-help: $*" >&2
  exit 1
}

# Prints the 1-based number of the first line of "$2" matching "$1", or 0.
line_of() {
  awk -v pattern="$1" '$0 ~ pattern { print NR; found = 1; exit } END { if (!found) print 0 }' "$2"
}

# Prints the number of lines of "$2" matching "$1".
count_of() {
  awk -v pattern="$1" '$0 ~ pattern { n++ } END { print n + 0 }' "$2"
}

for flag in -help --help; do
  status=0
  "$exe" "$flag" >"$tmp/out" 2>"$tmp/err" || status=$?
  [ "$status" = 0 ] || fail "aeneas $flag exited $status"
  [ ! -s "$tmp/err" ] || fail "aeneas $flag wrote to stderr"

  count=$(count_of '^Maintained by Joshua Li:' "$tmp/out")
  [ "$count" = 1 ] || fail "aeneas $flag must print the footer once, found $count"
  grep -qxF "$maintainer" "$tmp/out" || fail "aeneas $flag: maintainer line mismatch"

  tail=$(tail -n 1 "$tmp/out")
  [ "$tail" = "$last" ] || fail "aeneas $flag: footer is not at the end of the help"

  usage_line=$(line_of '^Usage:' "$tmp/out")
  option_line=$(line_of '^ +-version ' "$tmp/out")
  footer_line=$(line_of '^Maintained by ' "$tmp/out")
  [ "$usage_line" -gt 0 ] && [ "$usage_line" -lt "$option_line" ] &&
    [ "$option_line" -lt "$footer_line" ] ||
    fail "aeneas $flag: expected usage, options, then footer"
done

# The footer belongs to the help only.
status=0
"$exe" -version >"$tmp/out" 2>&1 || status=$?
[ "$status" = 0 ] || fail "aeneas -version exited $status"
count=$(count_of 'Maintained by' "$tmp/out")
[ "$count" = 0 ] || fail "aeneas -version must not print the footer"
version=$(cat "$tmp/out")
case "$version" in
  "aeneas "*) ;;
  *) fail "aeneas -version output changed: $version" ;;
esac

# A usage error goes to stderr with exit code 2 and carries no footer.
status=0
"$exe" -no-such-option >"$tmp/out" 2>"$tmp/err" || status=$?
[ "$status" = 2 ] || fail "unknown option must exit 2, got $status"
[ ! -s "$tmp/out" ] || fail "usage errors must not write to stdout"
count=$(count_of 'Maintained by' "$tmp/err")
[ "$count" = 0 ] || fail "usage errors must not print the footer"

echo "check-help: ok"
