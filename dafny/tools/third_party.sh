# Shared by the third-party research tool commands. Their code and downloads are
# untrusted: each is pinned to a commit, kept in its own git-ignored directory,
# and built and run in a bubblewrap sandbox that sees only the system
# installation and that directory, with an empty environment and no home.

# Set TOOL_DIR for the named tool and check what every tool needs.
use_tool_directory() {
  local need
  for need in bwrap git dotnet; do
    command -v "$need" >/dev/null || { echo "This command needs $need on PATH." >&2; exit 1; }
  done
  TOOL_DIR="$ROOT_DIR/build/third-party/$1"
  mkdir -p "$TOOL_DIR/home"
}

# Run a command in the sandbox, at /tool. The first argument is "online" or "offline".
sandbox() {
  local network=()
  [[ "$1" != online ]] || network=(--share-net)
  shift
  bwrap --unshare-all "${network[@]}" --die-with-parent \
    --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/sbin /sbin \
    --symlink usr/lib /lib --symlink usr/lib64 /lib64 --ro-bind /etc /etc \
    --ro-bind-try /run/systemd/resolve /run/systemd/resolve \
    --proc /proc --dev /dev --tmpfs /tmp \
    --bind "$TOOL_DIR" /tool --ro-bind "$Z3_PATH" /z3 --chdir /tool \
    --clearenv --setenv PATH /usr/bin:/bin --setenv HOME /tool/home --setenv LANG C.UTF-8 \
    --setenv NUGET_PACKAGES /tool/home/nuget --setenv DOTNET_CLI_TELEMETRY_OPTOUT 1 \
    --setenv DOTNET_NOLOGO 1 --setenv DOTNET_ROLL_FORWARD Major \
    "$@"
}

# Check out one commit of a repository under TOOL_DIR, fetching it on first use.
fetch_commit() {
  local url=$1 commit=$2 name=$3
  # Even this git command runs sandboxed: the checkout's configuration is untrusted.
  [[ "$(sandbox offline git -C "$name" rev-parse -q --verify HEAD 2>/dev/null)" != "$commit" ]] || return 0
  echo "Fetching $url at $commit"
  sandbox online bash -ec '
    git init -q "$1"
    git -C "$1" fetch -q --depth 1 "$2" "$3"
    git -C "$1" checkout -q FETCH_HEAD' fetch "$name" "$url" "$commit"
}
