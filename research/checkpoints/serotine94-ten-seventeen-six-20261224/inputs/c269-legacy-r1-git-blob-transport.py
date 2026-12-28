"""Exact legacy R1 Git-blob transport overlay; source preparation only.
The original adapter, provider specifications, archive/member hashes, and every
other URL branch remain unchanged. No network or file action occurs on import.
"""
import base64
import hashlib
import io
import json

_PROVIDER = {
    "bytes": 653531,
    "commit": "47acf2bdf443d84f8ba7bb4960ad210441a4765a",
    "download_limit_bytes": 16777216,
    "format": "zip",
    "kind": "repository_file",
    "path": "research/checkpoints/serotine1-nongrowth/verified_objects.zip",
    "sha256": "81fe9067383b18dcffa311dce281210944d08285cd65a0f31d6f34fa522814bb",
}
_BLOB = "c4de87bb6d8bc4468ed3a8269aa5b21b8b56acf8"
_CONTENTS = "contents/" + _PROVIDER["path"] + "?ref=" + _PROVIDER["commit"]
_RAW_ACCEPT = "application/vnd.github.raw+json"
_JSON_LIMIT = 2 * _PROVIDER["bytes"] + 8192
_DIAGNOSTIC = "legacy-r1-git-blob-transport-diagnostic.json"


def _decode_exact(document, observed):
    observed["phase"] = "git_blob_metadata"
    if not isinstance(document, dict):
        raise RuntimeError("Pinned Git blob response is not an object")
    size = document.get("size")
    observed["metadata_bytes"] = size if type(size) is int and size >= 0 else None
    observed["metadata_blob_matches"] = document.get("sha") == _BLOB
    observed["metadata_encoding_base64"] = document.get("encoding") == "base64"
    if (document.get("sha") != _BLOB or size != _PROVIDER["bytes"] or
            document.get("encoding") != "base64" or
            not isinstance(document.get("content"), str)):
        raise RuntimeError("Pinned Git blob metadata mismatch")
    observed["phase"] = "base64_decode"
    try:
        raw = base64.b64decode(document["content"].replace("\n", ""), validate=True)
    except (ValueError, TypeError):
        raise RuntimeError("Pinned Git blob base64 mismatch") from None
    observed["decoded_bytes"] = len(raw)
    observed["decoded_sha256"] = hashlib.sha256(raw).hexdigest()
    header = b"blob " + str(len(raw)).encode("ascii") + b"\0"
    observed["decoded_git_blob"] = hashlib.sha1(header + raw).hexdigest()
    observed["phase"] = "decoded_size"
    if len(raw) != _PROVIDER["bytes"]:
        raise RuntimeError("Pinned Git blob decoded size mismatch")
    observed["phase"] = "decoded_git_identity"
    if observed["decoded_git_blob"] != _BLOB:
        raise RuntimeError("Pinned Git blob identity mismatch")
    observed["phase"] = "original_archive_sha256"
    if observed["decoded_sha256"] != _PROVIDER["sha256"]:
        raise RuntimeError("Pinned original archive SHA256 mismatch")
    return raw


def install(inputs, save):
    if inputs.config["archives"].get("r1_objects") != _PROVIDER:
        raise RuntimeError("R1 transport requires the exact original provider")
    if getattr(inputs, "_r1_git_blob_transport_installed", False):
        raise RuntimeError("R1 transport is already installed")
    previous_api = inputs.api

    def pinned_api(suffix, accept="application/vnd.github+json"):
        if suffix != _CONTENTS or accept != _RAW_ACCEPT:
            return previous_api(suffix, accept)
        observed = {
            "schema": "P196_R94_LEGACY_R1_GIT_BLOB_TRANSPORT_V1",
            "status": "STARTED",
            "phase": "git_blob_request",
            "original_provider": dict(_PROVIDER),
            "transport": "immutable_git_blob_json_base64",
            "expected_git_blob": _BLOB,
            "json_response_limit_bytes": _JSON_LIMIT,
            "media_type": None,
            "content_encoding": None,
            "http_status": None,
            "reported_response_bytes": None,
            "observed_response_bytes": None,
            "response_body_complete": None,
            "response_sha256": None,
            "response_prefix_sha256": None,
            "decoded_bytes": None,
            "decoded_sha256": None,
            "decoded_git_blob": None,
            "original_adapter_bytes_changed": False,
            "original_transfer_sha256_check_retained": True,
            "original_member_checks_retained": True,
            "accepted_dependency_rebuilds": 0,
            "accepted_dependency_replays": 0,
            "new_acceptance_claimed": False,
            "response_body_disclosed": False,
            "tokens_or_authentication_headers_disclosed": False,
        }
        try:
            with previous_api("git/blobs/" + _BLOB, "application/vnd.github+json") as stream:
                observed["phase"] = "bounded_json_response"
                headers = getattr(stream, "headers", {})
                media = (headers.get("Content-Type", "").split(";", 1)[0].strip().lower())
                observed["media_type"] = media if media in {
                    "application/json", "application/vnd.github+json",
                    "application/octet-stream", "text/plain", "text/html"} else "OTHER"
                encoding = headers.get("Content-Encoding", "identity").strip().lower()
                observed["content_encoding"] = encoding if encoding in {
                    "identity", "gzip", "deflate", "br"} else "OTHER"
                length = headers.get("Content-Length", "")
                if length.isascii() and length.isdigit() and len(length) <= 10:
                    observed["reported_response_bytes"] = int(length)
                status = stream.getcode() if hasattr(stream, "getcode") else None
                observed["http_status"] = status if type(status) is int and 100 <= status <= 599 else None
                encoded = stream.read(_JSON_LIMIT + 1)
            observed["observed_response_bytes"] = len(encoded)
            observed["response_body_complete"] = len(encoded) <= _JSON_LIMIT
            response_hash = hashlib.sha256(encoded).hexdigest()
            if len(encoded) > _JSON_LIMIT:
                observed["response_prefix_sha256"] = response_hash
                raise RuntimeError("Pinned Git blob JSON exceeded its size cap")
            observed["response_sha256"] = response_hash
            observed["phase"] = "json_decode"
            try:
                document = json.loads(encoded)
            except (UnicodeError, ValueError):
                raise RuntimeError("Pinned Git blob JSON mismatch") from None
            raw = _decode_exact(document, observed)
        except Exception:
            observed["status"] = "FAILED"
            save(_DIAGNOSTIC, observed)
            raise RuntimeError("Pinned R1 Git blob transport failed; see bounded diagnostic") from None
        observed["phase"] = "returned_to_unchanged_transfer"
        observed["status"] = "EXACT_ORIGINAL_ARCHIVE_BYTES_READY"
        save(_DIAGNOSTIC, observed)
        return io.BytesIO(raw)

    inputs.api = pinned_api
    inputs._r1_git_blob_transport_installed = True
