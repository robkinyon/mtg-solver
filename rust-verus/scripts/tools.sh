# Sourced by check.sh. Fetches the pinned Verus release and cargo-llvm-cov,
# checks them, and puts them on PATH. The Rust toolchain is rust-toolchain.toml.

verus_version=0.2026.12.20.7c69201
verus_sha256=eadaef1792343e7bb8c220d63411d228d898085f5a66bca79e15754cf443b365
llvm_cov_version=0.9.4
llvm_cov_sha256=d01fe75620737e7319bedcee93cd3a44d312ed0c0702cff6d4ea3e1a1f98b482

tools="${XDG_DATA_HOME:-$HOME/.local/share}/mtg-tools"

# fetch URL SHA256 DIRECTORY: unpack the archive into the directory, once.
fetch() {
    local url=$1 sha256=$2 directory=$3 download
    [ -d "$directory" ] && return
    download=$(mktemp -d)
    curl --fail --silent --show-error --location --output "$download/archive" "$url"
    echo "$sha256  $download/archive" | sha256sum --check --quiet
    mkdir "$download/unpacked"
    case $url in
        *.zip) unzip -q "$download/archive" -d "$download/unpacked" ;;
        *) tar -xzf "$download/archive" -C "$download/unpacked" ;;
    esac
    mkdir -p "$(dirname "$directory")"
    mv "$download/unpacked" "$directory"
    rm -rf "$download"
}

github=https://github.com
fetch "$github/verus-lang/verus/releases/download/release/$verus_version/verus-$verus_version-x86-linux.zip" \
    "$verus_sha256" "$tools/verus-$verus_version"
fetch "$github/taiki-e/cargo-llvm-cov/releases/download/v$llvm_cov_version/cargo-llvm-cov-x86_64-unknown-linux-gnu.tar.gz" \
    "$llvm_cov_sha256" "$tools/cargo-llvm-cov-$llvm_cov_version"

PATH="$tools/verus-$verus_version/verus-x86-linux:$tools/cargo-llvm-cov-$llvm_cov_version:${CARGO_HOME:-$HOME/.cargo}/bin:$PATH"
