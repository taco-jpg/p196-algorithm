#!/usr/bin/env python3
"""One admitted tools-only runtime ZIP; fixed GitHub reads, no retries or publication."""
import hashlib, json, os, re, ssl, stat, time
from pathlib import Path
import urllib.error, urllib.parse, urllib.request
API = "https://api.github.com/repos/taco-jpg/p196-algorithm"
REPOSITORY_ID = 1417407400
TARGET = {"artifact_id":17786433755,"run_id":51633588102,
          "artifact_name":"p196-native-runtime-51633588102-1",
          "archive":{"bytes":563141676,"sha256":"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"}}
LIMITS = {"wall_seconds":900,"request_seconds":30,"metadata_gets":2,"archive_gets":1,
          "signed_delivery_gets":1,"requests":4,"metadata_response_bytes":131072,
          "error_response_bytes":4096,"redirect_response_bytes":4096,
          "received_bytes":563407916}
RUN_URL = API + "/actions/runs/" + str(TARGET["run_id"])
ARTIFACT_URL = API + "/actions/artifacts/" + str(TARGET["artifact_id"])
ZIP_URL = ARTIFACT_URL + "/zip"
DOWNLOAD_SUFFIXES = (".blob.core.windows.net", ".actions.githubusercontent.com")
class Stop(Exception): pass

def need(value, code):
    if not value:
        raise Stop(code)

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def encode(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode("ascii")

def parse(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "DUPLICATE_JSON_KEY")
            result[key] = value
        return result
    def constant(_):
        raise Stop("NONFINITE_JSON")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_constant=constant)

def delivery_url(url):
    need(isinstance(url, str) and 0 < len(url) <= 16384, "DELIVERY_LOCATION_LENGTH")
    p = urllib.parse.urlsplit(url)
    need(p.scheme == "https" and p.port in (None, 443) and p.username is None
         and p.password is None and not p.fragment and p.hostname is not None
         and re.fullmatch(r"[a-z0-9.-]+", p.hostname) is not None
         and any(p.hostname.endswith(suffix) for suffix in DOWNLOAD_SUFFIXES)
         and not any(ord(c) < 32 or ord(c) == 127 for c in url), "DELIVERY_URL_SCOPE")
    return url

def safe_error(exc):
    if isinstance(exc, Stop) and re.fullmatch(r"[A-Z0-9_]{1,96}", str(exc)):
        return str(exc)
    if isinstance(exc, (TimeoutError, urllib.error.URLError)):
        return "TRANSPORT_FAILURE"
    if isinstance(exc, MemoryError):
        return "MEMORY_FAILURE"
    if isinstance(exc, (OSError, ValueError, TypeError, KeyError)):
        return "LOCAL_OR_RESPONSE_FAILURE"
    return "UNEXPECTED_FAILURE"

def response_headers(response):
    result = {}
    for name in ("X-RateLimit-Limit", "X-RateLimit-Remaining", "X-RateLimit-Used",
                 "X-RateLimit-Reset", "Retry-After"):
        value = response.headers.get(name)
        if value is not None and re.fullmatch(r"[0-9]{1,20}", value):
            result[name.lower()] = int(value)
    request_id = response.headers.get("X-GitHub-Request-Id")
    if request_id is not None and re.fullmatch(r"[A-Za-z0-9:._-]{1,128}", request_id):
        result["request_id"] = request_id
    return result

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None

def verify_run(value):
    need(value.get("id")==TARGET["run_id"] and type(value.get("run_attempt")) is int
         and value["run_attempt"]>=1 and value.get("status")=="completed"
         and re.fullmatch("[0-9a-f]{40}",value.get("head_sha","")) is not None
         and value.get("repository",{}).get("id")==REPOSITORY_ID
         and value.get("head_repository",{}).get("id")==REPOSITORY_ID,"RUNTIME_RUN_METADATA")
    return {key:value.get(key) for key in ("id","run_attempt","head_sha","head_branch","status","conclusion","path")}

def verify_artifact(value, run):
    link=value.get("workflow_run",{})
    need(value.get("id")==TARGET["artifact_id"] and value.get("name")==TARGET["artifact_name"]
         and value.get("size_in_bytes")==TARGET["archive"]["bytes"] and value.get("expired") is False
         and value.get("digest")=="sha256:"+TARGET["archive"]["sha256"]
         and value.get("url")==ARTIFACT_URL and value.get("archive_download_url")==ZIP_URL
         and link.get("id")==TARGET["run_id"] and link.get("head_sha")==run["head_sha"]
         and link.get("head_branch")==run["head_branch"]
         and link.get("repository_id")==REPOSITORY_ID
         and link.get("head_repository_id")==REPOSITORY_ID,"RUNTIME_ARTIFACT_METADATA")

class RuntimeFetch:
    def __init__(self, token, context, D, directory, evidence, deadline, opener=None, clock=time.monotonic):
        need(isinstance(token,str) and 20<=len(token)<=4096 and token.isascii()
             and not any(ord(c)<33 or ord(c)==127 for c in token),"JOB_TOKEN")
        self.token,self.context,self.D=token,context,D
        self.directory,self.evidence=Path(directory),Path(evidence)
        self.clock,self.deadline=clock,min(deadline,clock()+LIMITS["wall_seconds"])
        self.opener=opener or urllib.request.build_opener(urllib.request.ProxyHandler({}),NoRedirect(),
            urllib.request.HTTPSHandler(context=ssl.create_default_context()))
        self.counts=dict(metadata_gets=0,archive_gets=0,signed_delivery_gets=0,requests=0,received_bytes=0)
        self.http,self.metadata=[],[]
        self.stage,self.complete,self.failure="before_metadata",False,None
        self.archive_identity,self.retained_prefix=None,None
        self.seen=set()

    def receipt(self):
        return {"schema":"p196.hosted.outercatalog.runtime-fetch.v1","target":TARGET,
                "context":self.context,"stage":self.stage,"complete":self.complete,"failure":self.failure,
                "counts":self.counts,"http":self.http,"metadata":self.metadata,
                "archive_identity":self.archive_identity,"retained_prefix":self.retained_prefix,
                "retry_performed":False,"repository_writes":0,"native_commands":0,
                "original_FULL_LOG_requests":0,"original_FULL_ZIP_requests":0,
                "signed_urls_or_tokens_emitted":False}

    def save(self):
        self.D.checkpoint(self.evidence/"runtime-fetch.json",self.receipt())

    def remaining(self):
        remaining=self.deadline-self.clock()
        need(remaining>0,"RUNTIME_FETCH_DEADLINE")
        return remaining

    def once(self,url,category):
        self.remaining()
        need(category in ("metadata_gets","archive_gets","signed_delivery_gets"),"REQUEST_CATEGORY")
        need((category=="metadata_gets" and url in (RUN_URL,ARTIFACT_URL)) or
             (category=="archive_gets" and url==ZIP_URL) or category=="signed_delivery_gets","REQUEST_SCOPE")
        authenticated=category!="signed_delivery_gets"
        if not authenticated: delivery_url(url)
        need((category,url) not in self.seen and self.counts[category]<LIMITS[category]
             and self.counts["requests"]<LIMITS["requests"],"REQUEST_COUNT")
        self.seen.add((category,url));self.counts[category]+=1;self.counts["requests"]+=1
        row={"sequence":self.counts["requests"],"category":category,"method":"GET",
             "authenticated":authenticated,"status":None,"outcome":"SENT_RESPONSE_UNKNOWN"}
        self.http.append(row);self.save()
        headers={"User-Agent":"p196-hosted-outercatalog-runtime-v1","Accept-Encoding":"identity"}
        if authenticated:
            headers.update({"Authorization":"Bearer "+self.token,"Accept":"application/vnd.github+json",
                            "X-GitHub-Api-Version":"2022-11-28"})
        request=urllib.request.Request(url,headers=headers,method="GET")
        try: response=self.opener.open(request,timeout=min(LIMITS["request_seconds"],self.remaining()))
        except urllib.error.HTTPError as exc: response=exc
        row.update(status=int(response.code),headers=response_headers(response),outcome="HTTP_RESPONSE_RECEIVED")
        self.save()
        return response,row

    def header(self,response,maximum):
        need(response.headers.get("Content-Encoding","identity").lower() in ("","identity"),"RESPONSE_ENCODING")
        value=response.headers.get("Content-Length")
        need(value is None or re.fullmatch("[0-9]{1,20}",value) is not None,"CONTENT_LENGTH_SHAPE")
        need(value is None or int(value)<=maximum,"DECLARED_RESPONSE_LIMIT")
        return None if value is None else int(value)

    def small(self,response,row,maximum):
        declared=self.header(response,maximum);parts=[];size=0
        while True:
            self.remaining();part=response.read(min(65536,maximum+1-size))
            if not part:break
            size+=len(part);self.counts["received_bytes"]+=len(part)
            need(size<=maximum and self.counts["received_bytes"]<=LIMITS["received_bytes"],"RESPONSE_LIMIT")
            parts.append(part)
        raw=b"".join(parts);need(declared is None or declared==len(raw),"RESPONSE_LENGTH")
        row["body_identity"]=identity(raw)
        return raw

    def expect(self,response,row,status,maximum):
        if response.code!=status:
            try: row["rejected_body_identity"]=identity(self.small(response,row,LIMITS["error_response_bytes"]))
            except BaseException: row["rejected_body_complete"]=False
            raise Stop("HTTP_STATUS_REJECTED")
        return self.small(response,row,maximum)

    def metadata_get(self,url,label):
        response,row=self.once(url,"metadata_gets")
        try:
            need(response.geturl()==url,"METADATA_RESPONSE_URL")
            raw=self.expect(response,row,200,LIMITS["metadata_response_bytes"])
            value=parse(raw)
            self.D.write_new(self.evidence/(label+".json"),raw)
            self.metadata.append({"role":label,"identity":identity(raw)})
            self.save()
            return value
        finally: response.close()

    def stream_archive(self,response,row):
        need(response.code==200,"ARCHIVE_HTTP_STATUS")
        declared=self.header(response,TARGET["archive"]["bytes"])
        need(declared is None or declared==TARGET["archive"]["bytes"],"ARCHIVE_DECLARED_LENGTH")
        destination=self.directory/"runtime-original.zip"
        fd=os.open(destination,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
        h,g,count=hashlib.sha256(),hashlib.sha1(),0
        g.update(b"blob "+str(TARGET["archive"]["bytes"]).encode("ascii")+b"\0")
        try:
            while True:
                self.remaining()
                part=response.read(min(1048576,TARGET["archive"]["bytes"]+1-count))
                if not part:break
                self.counts["received_bytes"]+=len(part)
                need(count+len(part)<=TARGET["archive"]["bytes"]
                     and self.counts["received_bytes"]<=LIMITS["received_bytes"],"ARCHIVE_RESPONSE_LIMIT")
                view=memoryview(part)
                while view:
                    written=os.write(fd,view);need(written>0,"ARCHIVE_SHORT_WRITE");view=view[written:]
                count+=len(part);h.update(part);g.update(part)
            os.fsync(fd)
        finally: os.close(fd)
        self.retained_prefix=self.D.file_pin(destination,TARGET["archive"]["bytes"],True)
        expected={"bytes":count,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
        need(count==TARGET["archive"]["bytes"] and (declared is None or count==declared)
             and h.hexdigest()==TARGET["archive"]["sha256"]
             and self.retained_prefix==expected,"RUNTIME_WHOLE_ZIP_IDENTITY")
        self.archive_identity=expected;row["body_identity"]=expected
        return destination

    def execute(self):
        try:
            self.stage="runtime_run_metadata"
            run=verify_run(self.metadata_get(RUN_URL,"runtime-run-metadata"))
            self.stage="runtime_artifact_metadata"
            verify_artifact(self.metadata_get(ARTIFACT_URL,"runtime-artifact-metadata"),run)
            self.stage="runtime_archive_redirect";self.save()
            response,row=self.once(ZIP_URL,"archive_gets")
            try:
                need(response.geturl()==ZIP_URL,"ARCHIVE_RESPONSE_URL")
                self.expect(response,row,302,LIMITS["redirect_response_bytes"])
                location=delivery_url(response.headers.get("Location"))
            finally:response.close()
            self.stage="runtime_archive_delivery";self.save()
            response,row=self.once(location,"signed_delivery_gets")
            try:
                need(response.geturl()==location,"DELIVERY_RESPONSE_URL")
                result=self.stream_archive(response,row)
            finally:response.close()
            self.stage="whole_zip_authenticated";self.complete=True;self.save()
            return result
        except BaseException as exc:
            self.failure=safe_error(exc)
            partial=self.directory/"runtime-original.zip"
            if partial.exists():
                try:self.retained_prefix=self.D.file_pin(partial,TARGET["archive"]["bytes"],True)
                except BaseException:self.retained_prefix=None
            self.save()
            raise
        finally:self.token=""
