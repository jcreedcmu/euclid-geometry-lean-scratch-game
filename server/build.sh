#!/usr/bin/env bash

# Build the repository's Lake workspace, which the relay serves.
cd "$(dirname $0)/.." && lake build
