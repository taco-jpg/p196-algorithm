# Narrow original-artifact HTTP successor

Original push run52775321786 failed with HTTPError at download_exact_original_zip, after its guard and original run/artifact metadata checks. Complete original failure packet501037a4052e8b9453fda98a7e79afada83b9537 is preserved. The original diagnostic did not contain the HTTP code, so this correction does not assign a retrospective code or claim a proven authorization cause.

The official artifact download endpoint recommends Accept: application/vnd.github+json and returns a redirect. The original ZIP call used application/octet-stream. This successor changes only that call's media-type value and adds safe HTTP diagnostics: numeric status, the standard HTTPStatus reason phrase, and a two-value API/storage endpoint classification. It never prints a URL, token, response body or raw server reason.

The entire24,223-byte original source is recovered by the exact inverse in exact_edits.json. New source24,866bytes. All ZIP/member/hash/resource/framing logic, original44members and emitter body are literal. Policy changes only activation_base from the actual failed head. Both workflow source bootstrap hashes change; all other workflow bytes are literal. The guard/common and all61other execution entries, five maintenance inputs and ten policies stay unchanged. No23-reference correction is included.

Candidate896d1e78af23f42a7b869f4d1bc391d4f9fd8ec5 uses tree5adde817a660a1572f27995833a572ed363a73a6 and exact7a60824e6ff0d35d4971430ca0b841f63142ee1c soleparent/base/event.before. Pending review manifest44b308254275d86174c58fa948a152534b043e57 cannot enter before genuine PASS binding. Root owns the final same-tree manifest and normal forward activation.

Actual author checks152/0. No new Python, artifact download, ZIP read, maintenance generation, native or ref action. Successful original custody still requires an actual reviewed execution; original generated files are not reconstructed.
