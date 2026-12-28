#!/bin/sh
# Optional: installs the pinned elan release into $HOME/.elan if it is missing.
# The Lean version itself comes from lean-toolchain.
set -eu
elan_version=v4.2.4
if [ ! -x "$HOME/.elan/bin/elan" ]; then
    case "$(uname -m)" in
    x86_64) arch=x86_64 sum=42b94d4244e8353142c456ec0e4ca6528fd898a6c604d4059f494e706e431f63 ;;
    aarch64) arch=aarch64 sum=05febd124d84ebf994b2e7479922a5650b1e950c17ae3bd1ddd776b65bb72bf9 ;;
    *) echo "unsupported architecture: $(uname -m)" >&2; exit 1 ;;
    esac
    for t in curl tar sha256sum; do
        command -v "$t" >/dev/null || { echo "missing prerequisite: $t" >&2; exit 1; }
    done
    elan_dir=$(mktemp -d)
    trap 'rm -rf "$elan_dir"' EXIT HUP INT TERM
    curl -fsSL --retry 3 "https://github.com/leanprover/elan/releases/download/$elan_version/elan-$arch-unknown-linux-gnu.tar.gz" -o "$elan_dir/elan.tar.gz"
    echo "$sum  $elan_dir/elan.tar.gz" | sha256sum -c -
    tar xzf "$elan_dir/elan.tar.gz" -C "$elan_dir"
    "$elan_dir/elan-init" -y --no-modify-path --default-toolchain none
fi
echo "PASS elan available at $HOME/.elan/bin"
