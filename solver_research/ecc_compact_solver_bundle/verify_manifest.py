#!/usr/bin/env python3
import hashlib,json
from pathlib import Path
root=Path(__file__).resolve().parent
manifest=json.loads((root/'MANIFEST.json').read_text())
for name,metadata in manifest['files'].items():
 data=(root/name).read_bytes()
 assert len(data)==metadata['bytes'],name
 assert hashlib.sha256(data).hexdigest()==metadata['sha256'],name
print('Verified',len(manifest['files']),'files; all sizes and SHA-256 hashes match.')
