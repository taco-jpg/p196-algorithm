# Exact completed quad artifact recovery

This read-only job retains the original completed artifact without running its program.
The final result and witness must match their already observed byte counts and SHA256 pins.
All original extracted files and all 43 recorded chunk hashes are checked and retained.
Selected exact JSON bytes are emitted as indexed base64 records for remote recovery.
The original artifact is preserved even if later receipt validation fails.
The original compressed ZIP digest remains a metadata and official-downloader pin.
No new query, Lean computation, cache write, ref update, or mathematical acceptance is performed.
