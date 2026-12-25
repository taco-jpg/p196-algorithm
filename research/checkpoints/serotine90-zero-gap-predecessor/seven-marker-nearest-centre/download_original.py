#!/usr/bin/env python3
"""Download one original accepted Centre ZIP; authenticate its complete bytes."""
import hashlib, importlib.util, json, os, re, sys
from pathlib import Path
import urllib.parse, urllib.request
packet=Path(__file__).resolve(strict=True).parent
spec=importlib.util.spec_from_file_location("seven_centre_intake",packet/"restore_inputs.py")
assert spec is not None and spec.loader is not None
t=importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_seven_producer_pins()
t.require_seven_target_pins()
centre=t.load_centre_authority()
m=json.loads((packet/"candidate-inputs.json").read_text())
assert isinstance(m["base_commit"],str) and re.fullmatch("[0-9a-f]{40}",m["base_commit"])
assert m["donors"]==t.seven_donor_metadata()
assert m["accepted_dependencies"]==t.SEVEN_KEYS
assert [row["module"] for row in m["targets"]]==t.TARGET_MODULES and m["endpoints"]==t.ENDPOINTS
assert len(sys.argv)==2
tmp=Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
destination=Path(sys.argv[1]).absolute()
assert destination.parent.resolve(strict=True)==tmp
assert not destination.exists() and not destination.is_symlink()
class CredentialFreeRedirect(urllib.request.HTTPRedirectHandler):
    max_redirections=4
    def redirect_request(self,request,response,code,message,headers,new_url):
        if urllib.parse.urlsplit(new_url).scheme!="https":
            raise RuntimeError("Non-HTTPS artifact redirect rejected")
        redirected=super().redirect_request(request,response,code,message,headers,new_url)
        if redirected is not None:
            redirected.remove_header("Authorization")
        return redirected
url="https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/"+str(centre.PRODUCER_ARTIFACT_ID)+"/zip"
request=urllib.request.Request(url,headers={
    "Accept":"application/vnd.github+json",
    "Authorization":"Bearer "+os.environ["GH_TOKEN"],
    "X-GitHub-Api-Version":"2022-11-28",
    "User-Agent":"p196-original-centre-input-reader",
})
opener=urllib.request.build_opener(CredentialFreeRedirect())
digest=hashlib.sha256()
size=0
try:
    with opener.open(request,timeout=60) as response,destination.open("xb") as stream:
        if response.status!=200:
            raise RuntimeError("Original artifact HTTP status mismatch")
        while True:
            chunk=response.read(1024*1024)
            if not chunk:
                break
            size+=len(chunk)
            if size>centre.PRODUCER_ZIP_BYTES:
                raise RuntimeError("Original archive exceeds its pinned size")
            digest.update(chunk)
            stream.write(chunk)
        stream.flush()
        os.fsync(stream.fileno())
except BaseException:
    raise RuntimeError("Original artifact download failed; no proof execution authorized") from None
assert size==centre.PRODUCER_ZIP_BYTES,"Original ZIP size mismatch"
assert digest.hexdigest()==centre.PRODUCER_ZIP_SHA256,"Original ZIP SHA256 mismatch"
receipt={
    "status":"EXACT_ORIGINAL_CENTRE_ZIP_DOWNLOADED","artifact_id":centre.PRODUCER_ARTIFACT_ID,
    "run_id":centre.PRODUCER_RUN_ID,"bytes":size,"sha256":digest.hexdigest(),
    "download_requests":1,"archive_exports":0,"compiler_invocations":0,"kernel_replay_invocations":0,
}
(tmp/(t.RUNTIME+"-centre-download.json")).write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt,sort_keys=True))
