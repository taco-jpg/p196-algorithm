import time
P196_RECOVERY_START = time.monotonic()
import base64, hashlib, json, os, signal, urllib.request
DATA_CAP = 120.0
PRIOR_DEBIT = 315.0
TASK_CAP = 600.0
def bootstrap_hard_stop(_signum, _frame):
    elapsed = time.monotonic() - P196_RECOVERY_START
    print("DATA_RECOVERY_BOOTSTRAP_HARD_DEADLINE " + json.dumps({
        "same_task":"p196-manager365-original7-first-return-native",
        "original_attempt":2, "recovery_attempt":1,
        "data_elapsed_seconds":elapsed, "prior_conservative_debit_seconds":PRIOR_DEBIT,
        "cumulative_observed_seconds":PRIOR_DEBIT+elapsed,
        "remaining_observed_seconds":TASK_CAP-PRIOR_DEBIT-elapsed,
        "data_cap_seconds":DATA_CAP, "native_calls":0}), flush=True)
    os._exit(124)
signal.signal(signal.SIGALRM, bootstrap_hard_stop)
signal.setitimer(signal.ITIMER_REAL, max(0.001, P196_RECOVERY_START+DATA_CAP-time.monotonic()))
if os.environ.get("P196_RECOVERY_ENABLED") != "ENABLED_BY_ROOT_REVIEW":
    raise SystemExit("DISABLED_NO_FETCH")
parameters_raw = base64.b64decode("ewogICJzY2hlbWEiOiAicDE5Ni5vcmlnaW5hbDcuYXR0ZW1wdDItZGF0YS1yZWNvdmVyeS1wYXJhbWV0ZXJzLnYxIiwKICAic3RhdHVzIjogIkJPVU5EX0FDVFVBTF9URVJNSU5BTF9PUklHSU5BTDdfQVJUSUZBQ1QiLAogICJ0YXNrIjogInAxOTYtbWFuYWdlcjM2NS1vcmlnaW5hbDctZmlyc3QtcmV0dXJuLW5hdGl2ZSIsCiAgIm9yaWdpbmFsX2F0dGVtcHQiOiAyLAogICJyZWNvdmVyeV9hdHRlbXB0IjogMSwKICAic291cmNlX3J1bl9pZCI6IDUyOTIwOTM1NTExLAogICJzb3VyY2Vfam9iX2lkIjogMTYzODQwNTgzODk5LAogICJzb3VyY2VfcnVuX2F0dGVtcHQiOiAxLAogICJzb3VyY2Vfd29ya2Zsb3dfaWQiOiA0NzUzMTk0NjgsCiAgInNvdXJjZV93b3JrZmxvd19wYXRoIjogIi5naXRodWIvd29ya2Zsb3dzL3AxOTYtb3JpZ2luYWw3LXBhY2thZ2Utcm9vdC1hdHRlbXB0Mi55bWwiLAogICJzb3VyY2VfaGVhZF9zaGEiOiAiZjQxMGMzZGE1OGU5NTExNTQ2YzYxYjg2M2YwYzBjNGEzNzAwOTRlZCIsCiAgInNvdXJjZV9jb25jbHVzaW9uIjogImZhaWx1cmUiLAogICJhcnRpZmFjdF9pZCI6IDE4MzExNDYyNDgxLAogICJhcnRpZmFjdF9uYW1lIjogInAxOTYtb3JpZ2luYWw3LTUyOTIwOTM1NTExLWF0dGVtcHQyIiwKICAiYXJ0aWZhY3RfYnl0ZXMiOiAxNzMyNTUzMzEsCiAgImFydGlmYWN0X3NoYTI1NiI6ICJhM2UwYmVmYjVjMDY4Nzk5MzI3ZGUyOWJlYzlkZjQyNDg2MWFkNGE5MzAwMDgyZDVkNWIzNWU0NDVmYjAzYTAzIiwKICAiYXJ0aWZhY3RfY3JlYXRlZF9hdCI6ICIyMDI2LTEyLTMxVDA3OjA5OjUwWiIsCiAgImFydGlmYWN0X2V4cGlyZXNfYXQiOiAiMjAyNy0wMS0zMFQwNzowOTo0NloiLAogICJvYnNlcnZlZF91cGxvYWRfZmlsZV9jb3VudCI6IDEzMiwKICAiZXhwZWN0ZWRfemlwX21lbWJlcl9jb3VudCI6IG51bGwsCiAgImNvdW50X3J1bGUiOiAiVXNlIHRoZSBhdXRoZW50aWNhdGVkIFpJUCdzIGFjdHVhbCBlbnRyaWVzLCByZWd1bGFyLWZpbGUgYW5kIGRpcmVjdG9yeSBjb3VudHMuIERvIG5vdCByZXVzZSB0aGUgcHJpb3I4OS1tZW1iZXIgY291bnQuIiwKICAiYXJjaGl2ZV9vbmx5X21lbWJlciI6ICJjaGVja2VyLy5sYWtlL2J1aWxkL2Jpbi9sZWFuNGNoZWNrZXIiLAogICJhcmNoaXZlX29ubHlfaWRlbnRpdHlfc3VwcGxpZXIiOiAiZXZpZGVuY2UvUlVOVElNRS5qc29uIy9jaGVja2VyX291dHB1dC9pZGVudGl0eSIsCiAgImFyY2hpdmVfb25seV9ydWxlIjogIlZhbGlkYXRlIHRoZSBhY3R1YWwgYXR0ZW1wdDIgcnVudGltZSBiaW5kaW5nIGFuZCBzdHJlYW0gYWxsIG9yaWdpbmFsIGNoZWNrZXIgYnl0ZXMvU0hBMjU2L0dpdC9DUkMuIERvIG5vdCBjcmVhdGUgb3IgY2xhaW0gYSBzdGFuZGFsb25lIGNoZWNrZXIgYmxvYi4iLAogICJ0YXNrX2NhcF9zZWNvbmRzIjogNjAwLAogICJwbGFubmVkX2RhdGFfY2FwX2NlaWxpbmdfc2Vjb25kcyI6IDEyMCwKICAiZGF0YV9jYXBfc2Vjb25kcyI6IDEyMCwKICAia25vd25fcHJpb3JfYmVmb3JlX25hdGl2ZTJfc2Vjb25kcyI6IDE2NiwKICAibmF0aXZlMl9jb25zZXJ2YXRpdmVfZGViaXRfc2Vjb25kcyI6IDE0OSwKICAicHJpb3JfY29uc2VydmF0aXZlX2RlYml0X3NlY29uZHMiOiAzMTUsCiAgIm1lYXN1cmVkX29yaWdpbmFsX2VsYXBzZWRfc2Vjb25kcyI6IDEzOC44NDE3MTk5NjUsCiAgImNvbnRyb2xsZXJfb3JpZ2luYWxfZWxhcHNlZF9zZWNvbmRzIjogMTMzLjgwNzYwNzk4Njk5OTk4LAogICJyZW1haW5pbmdfYXRfZGF0YV9lbnRyeV9zZWNvbmRzIjogMjg1LAogICJwcmlvcl9kZWJpdF9iYXNpcyI6ICJSb290LWNvbmZpcm1lZDE2NiBwcmlvciBuYXRpdmUxL0RBVEEgZGViaXQgcGx1cyBuYXRpdmUyIEFQSSBjcmVhdGVkMjAyNi0xMi0zMVQwNzowNzoyNlogdG8gdXBkYXRlZDIwMjYtMTItMzFUMDc6MDk6NTRaICgxNDggc2Vjb25kcyksIHBsdXMgb25lIHNlY29uZDsgdG90YWwzMTUuIE1lYXN1cmVkIG5hdGl2ZTIgdGhyb3VnaC1hcmNoaXZlMTM4Ljg0MTcxOTk2NSByZW1haW5zIHNlcGFyYXRlLiIsCiAgIm9yaWdpbmFsX3N0YWdlX3N0YXR1cyI6ICJPUklHSU5BTF9FWEVDVVRJT05fUkVQT1JUU19TSVhfUEFTU19PTkVfU1RSSUNUX0ZBSUxVUkVfVFdFTFZFX0xBVEVSX1VORU5URVJFRF9OT1RfQURPUFRFRCIsCiAgIm9yaWdpbmFsX2ZhaWx1cmVfY2F1c2UiOiAiVGFyZ2V0MyBUd29FbnRyeVR3b0FuY2VzdG9yQm91bmRhcnkgc3RyaWN0OiBvbWVnYTYwOjMxIGFuZCB0aHJlZSBtZW1iZXJzaGlwIERlY2lkYWJsZSBzeW50aGVzaXMgZXJyb3JzMjcyOjQwLzUxLzYyOyBleGFjdCBvcmlnaW5hbCBsb2c4YTBlYjQ3ZDU2NTFjNjY5OTBlODIxMzI3MjE4Mzk5N2RiMzk1MDUzIiwKICAib3JpZ2luYWxfdGVybWluYWxfc3VtbWFyeSI6IHsKICAgICJieXRlcyI6IDk3MzMsCiAgICAic2hhMjU2IjogImQ3MGVkOTQ1MzdkYjllNTc4YTI1YWNlYzJiYTA2ZWQ4YTJkNDE0ZGUxZmQzMWNiNWRmY2ViYmUwZTI4MTRjMzYiLAogICAgImdpdF9ibG9iIjogIjkwYTg0YTYwMmU1ZGUxYjliZWYxNDA4NjJjYmIxYmM1MTk5ZDc5MjUiCiAgfSwKICAib3JpZ2luYWxfb2JzZXJ2YXRpb25fcmVjb3JkcyI6IFsKICAgIHsKICAgICAgInBhdGgiOiAiT1JJR0lOQUxfSk9CLmxvZyIsCiAgICAgICJpZGVudGl0eSI6IHsKICAgICAgICAiYnl0ZXMiOiAyODQyODMsCiAgICAgICAgInNoYTI1NiI6ICI4ZDFjNWNkZGE0YjVjMDczMjVmMGUyOGI0MDUzNTI4OWViMmFkODk5M2FkZmZiNGVmY2MwYzRhOTk5OTlmNjVhIiwKICAgICAgICAiZ2l0X2Jsb2IiOiAiNzZhNDc2ZDFkODY1NmRlYjBmNTJhZGY2YWUyNDQ2ZjMxNmY0ZDBjZCIKICAgICAgfQogICAgfSwKICAgIHsKICAgICAgInBhdGgiOiAiT1JJR0lOQUxfUlVOX0FQSS5qc29uIiwKICAgICAgImlkZW50aXR5IjogewogICAgICAgICJieXRlcyI6IDEyNTc4LAogICAgICAgICJzaGEyNTYiOiAiNmVlOTQ4MmRkNjA0MmJkZTlhNGYxMWUzYTRiODA3OTJmZTdlNjk2NzU2MWE2YmNjODNhMzVkNjY3MzA2MTVkZSIsCiAgICAgICAgImdpdF9ibG9iIjogImI5YzA0MzkxOTg1M2JjMzc3ODQ4Mjc5MjUxZTZjYTdmNTY4YjA3NjAiCiAgICAgIH0KICAgIH0sCiAgICB7CiAgICAgICJwYXRoIjogIk9SSUdJTkFMX0FSVElGQUNUX0xJU1RfQVBJLmpzb24iLAogICAgICAiaWRlbnRpdHkiOiB7CiAgICAgICAgImJ5dGVzIjogNzcyLAogICAgICAgICJzaGEyNTYiOiAiMDNmYjZhYzRiZTg5NzhhYTIzOGZjNzA2ZWFhNDA3ZWJiNThhZTdkYjcyMWRlYjUwMTA3Y2E1OGFhZTNjMGRlNiIsCiAgICAgICAgImdpdF9ibG9iIjogIjY5MDBmYzUwNmJiYTQ3MjZiNmY1ZDMzZTc4ZjI3YjEwOGM3OThjNDMiCiAgICAgIH0KICAgIH0sCiAgICB7CiAgICAgICJwYXRoIjogIkFDVFVBTF9CSU5ESU5HX09SSUdJTkFMX0pTT04uanNvbiIsCiAgICAgICJpZGVudGl0eSI6IHsKICAgICAgICAiYnl0ZXMiOiAzMjQ5LAogICAgICAgICJzaGEyNTYiOiAiMTkyMTczM2I5NTg5NTFjMmQ3ZTY3ZjdiZmRhZWVlYWZjNzMwNzQ4ZTI0NzZkZjFmNDYxZmQ3ZGUzYTdlNmU5NSIsCiAgICAgICAgImdpdF9ibG9iIjogIjU5ZDRhZDVjNTdhYmJhODBhYWNiNGM1OTkyMTk0NzdiYTNkMThlYjYiCiAgICAgIH0KICAgIH0sCiAgICB7CiAgICAgICJwYXRoIjogIk9SSUdJTkFMX0VYRUNVVElPTi5qc29uIiwKICAgICAgImlkZW50aXR5IjogewogICAgICAgICJieXRlcyI6IDQ2MjA0LAogICAgICAgICJzaGEyNTYiOiAiYjRkY2E4Zjg1Zjg0N2E2MTkyNDBkNDBhM2E1ZmE2ZDdlYzA5YzQzZmQzMzNlOTZjMTA0MTJhMmMwYmEyNTA5OSIsCiAgICAgICAgImdpdF9ibG9iIjogIjM1MzE4OGIzODJhNmUwYjdjYmUxYjE3NTAzNjg3NmY2MjI5ZjUxYjgiCiAgICAgIH0KICAgIH0sCiAgICB7CiAgICAgICJwYXRoIjogIk9SSUdJTkFMX0ZBSUxFRF9TVFJJQ1QubG9nIiwKICAgICAgImlkZW50aXR5IjogewogICAgICAgICJieXRlcyI6IDI0NjUsCiAgICAgICAgInNoYTI1NiI6ICI4YTlmMmU0NDI4OGRlZmUwNTdlMTM5Y2FkNjY1ZTBiZmQ5MzRmYjliZjU0NmVhMDI4NDFkMTYyM2UwNWVmYzVkIiwKICAgICAgICAiZ2l0X2Jsb2IiOiAiOGEwZWI0N2Q1NjUxYzY2OTkwZTgyMTMyNzIxODM5OTdkYjM5NTA1MyIKICAgICAgfQogICAgfQogIF0sCiAgIm5hdGl2ZV9jYWxscyI6IDAsCiAgImF1dG9tYXRpY19uYXRpdmVfcmV0cnkiOiBmYWxzZSwKICAidGFza19sZWRnZXJfY29tbWVudCI6IDgyNDUxODI2NDEsCiAgInN1Y2Nlc3NmdWxfcmVhZGVyX2Jhc2UiOiAiNDE0OTUzM2E1NWFiMDNhMDU3NmE0ZDRiOTM3ZWFjMDFlMTQwYmNjNiIsCiAgInN1Y2Nlc3NmdWxfcmVhZGVyX2NvbXBsZXRlIjogIjBjYTI2ODFhMTczNmRlMzZhZTUzMzY1NGY3YmIxNjZiNjE5NzMwZTYiLAogICJwcmlvcl9yZWNvdmVyeV9pbmRleCI6ICJkYTVlYmUzZjJkODc2NzY3NTc0Mjg4ODhlYjZhYTM5YTQ2NDQ1NmYzIiwKICAicHJlc2VydmVkX3NwZWNpZmljYXRpb25fcmV2aWV3IjogIjY4NzhlMTY5NjgxOTIzOTE5ZGJiYThlOGY3ZDAwNGU2OGYyYzEzZDciCn0K", validate=True)
parameters_pin = {"bytes":4524,"sha256":"006f517f5784a54c18ce9ac25a38ecd2bbb4040258f5d243c01b31f5b91b5a31","git_blob":"efe7bb448bbb522434bfaa67426e63391902ad6b"}
def matches(raw, pin):
    return (len(raw) == pin["bytes"]
        and hashlib.sha256(raw).hexdigest() == pin["sha256"]
        and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == pin["git_blob"])
if not matches(parameters_raw, parameters_pin):
    raise SystemExit("PARAMETER_WHOLE_IDENTITY_MISMATCH")
parameters = json.loads(parameters_raw)
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise RuntimeError("READER_BOOTSTRAP_REDIRECT_FORBIDDEN")
reader_pin = {"bytes":26036,"sha256":"efd5545e839d7bc3bb33831fd084885fd73faa0241dd5277c7108f393102d5a5","git_blob":"083954e819753f804fffc886fedb15d6b3d46013"}
reader_url = "https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+reader_pin["git_blob"]
request = urllib.request.Request(reader_url, headers={
    "Authorization":"Bearer "+os.environ["GITHUB_TOKEN"],
    "Accept":"application/vnd.github+json",
    "X-GitHub-Api-Version":"2022-11-28",
    "User-Agent":"p196-original7-attempt2-data-bounded-bootstrap"})
try:
    remaining = P196_RECOVERY_START+DATA_CAP-time.monotonic()
    if remaining <= 8.0:
        raise RuntimeError("BOOTSTRAP_DEADLINE")
    with urllib.request.build_opener(NoRedirect()).open(request, timeout=min(15.0,remaining-8.0)) as response:
        if response.status != 200 or response.geturl() != reader_url:
            raise RuntimeError("READER_BOOTSTRAP_RESPONSE")
        response_bytes = response.read(131073)
    if len(response_bytes) > 131072:
        raise RuntimeError("READER_BOOTSTRAP_RESPONSE_CAP")
    document = json.loads(response_bytes)
    if (document.get("encoding") != "base64" or document.get("sha") != reader_pin["git_blob"]
        or document.get("size") != reader_pin["bytes"]):
        raise RuntimeError("READER_BOOTSTRAP_ENVELOPE")
    reader = base64.b64decode("".join(document["content"].split()), validate=True)
    if not matches(reader, reader_pin):
        raise RuntimeError("READER_BOOTSTRAP_WHOLE_IDENTITY")
    if time.monotonic() >= P196_RECOVERY_START+DATA_CAP-8.0:
        raise RuntimeError("READER_BOOTSTRAP_DEADLINE")
except BaseException as error:
    elapsed = time.monotonic()-P196_RECOVERY_START
    print("DATA_RECOVERY_BOOTSTRAP_FAILED " + json.dumps({
        "error_type":type(error).__name__, "data_elapsed_seconds":elapsed,
        "prior_conservative_debit_seconds":PRIOR_DEBIT,
        "cumulative_observed_seconds":PRIOR_DEBIT+elapsed,
        "remaining_observed_seconds":TASK_CAP-PRIOR_DEBIT-elapsed,
        "native_calls":0, "ref_writes":0}), flush=True)
    raise SystemExit(1)
exec(compile(reader, "recover_original7_attempt2.py", "exec"),
     {"__name__":"__main__", "P196_RECOVERY_START":P196_RECOVERY_START,
      "P196_RECOVERY_PARAMETERS":parameters})
