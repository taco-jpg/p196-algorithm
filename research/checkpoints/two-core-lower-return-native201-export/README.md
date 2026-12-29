# Disabled safe HTTP diagnostics repair for exporter201

The actual failure was the first GET of native run metadata, at main line97, before artifact download. The saved job log shows HTTP403 but no API body or response headers. Its cause remains unestablished. Root also reports the same first-GET failure for exporter202; this patch changes only201.

The patch preserves safe diagnostic fields in a flushed JSON job-log line: HTTP status, a fixed allowlisted message summary, x-ratelimit-remaining, x-ratelimit-reset and Retry-After. Unknown message text is withheld. Only bounded numeric headers or a strict GMT date form are published; other header values are withheld. Raw body/message, credentials, URLs and other headers are never printed. A 4096-byte error-body prefix is hashed only.

At most one additional request is allowed for the entire exporter, and only for GET. A bare403 does not qualify. Recognized rate-limit evidence or a502/503/504 response can qualify; explicit authentication/access-denial messages do not. Required Retry-After and primary reset waits are respected without shortening. Invalid or unavailable required wait data, waits over60 seconds, insufficient remaining240-second budget, POST requests and an already-used retry all stop after safe diagnostics.

The actual artifact/ZIP/redaction/detached publication logic is unchanged. No permissions, credentials, native limits or provider work are added. The source remains within the original20000-byte bootstrap bound. The workflow changes only the exact exporter SHA; the disabled template changes only its two hash fields. All actual activation/run/artifact fields remain unset.

Four source regions, one workflow substitution and two template fields have exact full inverses. Original failed source/workflow/template bodies remain in the reference carrier. Diagnostics are retained in job logs; the manifest stores its construction-time snapshot and the final result stores later records too.

This is an unexecuted source proposal requiring genuine Root review and a fresh actual export activation. No source/compiler/controller/exporter code was run. Existing native failures and costs are unchanged. Official rate-limit guidance is linked in the delta; no rate-limit endpoint probe or alternate credential is used.
