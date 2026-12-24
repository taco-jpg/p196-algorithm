#!/usr/bin/env python3
"""Read only the exact zero-job A85 runtime5 provider diagnostic."""
import hashlib
import html
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import re
import urllib.error
import urllib.parse
import urllib.request

REPO = "taco-jpg/p196-algorithm"
RUN = 51685037405
SOURCE = "7c664d7b02af1c6aecf8079362ac5cbc660f892d"
SUITE = 139677512628
MAX_BYTES = 3 * 1024 * 1024
OUT = Path(os.environ["RUNNER_TEMP"]) / "direct196-runtime5-diagnostic"
OUT.mkdir(parents=True, exist_ok=True)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

opener = urllib.request.build_opener(NoRedirect())
records = []
def read(name, url, authenticated):
    expected = "api.github.com" if authenticated else "github.com"
    if urllib.parse.urlparse(url).hostname != expected:
        raise ValueError("fixed official host")
    headers = {"User-Agent": "p196-exact-run-diagnostic", "Accept": "application/vnd.github+json" if authenticated else "text/html"}
    if authenticated:
        headers["Authorization"] = "Bearer " + os.environ["GITHUB_TOKEN"]
        headers["X-GitHub-Api-Version"] = "2022-11-28"
    request = urllib.request.Request(url, headers=headers, method="GET")
    try:
        with opener.open(request, timeout=30) as response:
            status, raw = response.status, response.read(MAX_BYTES + 1)
    except urllib.error.HTTPError as error:
        status, raw = error.code, error.read(MAX_BYTES + 1)
    if len(raw) > MAX_BYTES:
        raise ValueError("bounded diagnostic response")
    (OUT / name).write_bytes(raw)
    records.append({"file": name, "url": url, "http_status": status, "bytes": len(raw),
                    "sha256": hashlib.sha256(raw).hexdigest()})
    return status, raw

api = "https://api.github.com/repos/" + REPO
status, raw = read("run.original.json", api + "/actions/runs/" + str(RUN), True)
if status != 200:
    raise ValueError("original run unavailable")
run = json.loads(raw)
if (run["id"], run["head_sha"], run["run_attempt"], run["status"], run["conclusion"], run["check_suite_id"]) != (RUN, SOURCE, 1, "completed", "failure", SUITE):
    raise ValueError("exact original completed failure")
for kind in ("jobs", "artifacts"):
    status, raw = read(kind + ".original.json", api + "/actions/runs/" + str(RUN) + "/" + kind + "?per_page=100", True)
    if status != 200 or json.loads(raw)["total_count"] != 0:
        raise ValueError("exact zero-job zero-artifact run")
read("suite.original.json", api + "/check-suites/" + str(SUITE), True)
read("suite-checks.original.json", api + "/check-suites/" + str(SUITE) + "/check-runs?per_page=100", True)
status, page = read("run-page.original.html", "https://github.com/" + REPO + "/actions/runs/" + str(RUN), False)
text = page.decode("utf-8", errors="replace")
matches = []
for match in re.finditer(r"concurrency|queue|invalid workflow|annotation|maximum.{0,20}100", text, re.I):
    excerpt = html.unescape(re.sub(r"\s+", " ", text[max(0,match.start()-160):match.end()+500]))
    if excerpt not in matches:
        matches.append(excerpt)
    if len(matches) == 20:
        break
(OUT / "page-diagnostic-excerpts.json").write_text(json.dumps(matches, indent=2) + "\n")
receipt = {"schema": 1, "status": "EXACT_PROVIDER_RESPONSES_SAVED", "run": RUN, "source": SOURCE,
           "records": records, "page_http_status": status, "diagnostic_excerpts": matches,
           "lean_calls": 0, "maintenance_calls": 0, "catalog_calls": 0, "ref_updates": 0,
           "run_cancellations": 0, "failure_cause_inferred": False}
(OUT / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2), flush=True)
