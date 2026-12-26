import json, os, urllib.request, urllib.error
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None
repo = os.environ['GITHUB_REPOSITORY']
head = os.environ['GITHUB_SHA']
run = os.environ['GITHUB_RUN_ID']
assert repo == 'taco-jpg/p196-algorithm' and len(head) == 40 and run.isdigit()
token = os.environ['GH_TOKEN']
opener = urllib.request.build_opener(NoRedirect)
headers = ['X-RateLimit-Limit', 'X-RateLimit-Remaining', 'X-RateLimit-Used',
           'X-RateLimit-Reset', 'X-RateLimit-Resource', 'Retry-After']
paths = ['git/commits/' + head, 'actions/runs/' + run,
         'actions/runs?head_sha=' + head + '&per_page=100',
         'git/blobs/bff6c5f2eac833b979bf70836fa68f34354b7cc5']
result = {'schema':'p196-owned-provider-endpoint-metadata-v1',
          'source_commit':head, 'run_id':int(run),
          'attempt':int(os.environ['GITHUB_RUN_ATTEMPT']),
          'repository':repo, 'compiler_calls':0, 'checker_calls':0,
          'restoration_calls':0, 'original_proof_log_reads':0,
          'original_artifact_reads':0, 'requests':[], 'retry_calls':0}
for relative in paths:
    row = {'relative_endpoint':relative}
    request = urllib.request.Request('https://api.github.com/repos/' + repo + '/' + relative,
        headers={'Authorization':'Bearer ' + token, 'Accept':'application/vnd.github+json',
                 'X-GitHub-Api-Version':'2022-11-28'})
    try:
        with opener.open(request, timeout=30) as response:
            raw = response.read((8 << 20) + 1)
            row['http_status'] = response.status
            row['headers'] = {key:response.headers.get(key) for key in headers}
        if len(raw) > (8 << 20):
            row['status'] = 'BOUNDED_RESPONSE_REFUSED'
        else:
            body = json.loads(raw)
            keys = ['sha','id','run_attempt','head_sha','head_branch','path','event','total_count','size','encoding']
            row['identity'] = {key:body[key] for key in keys if key in body}
            row['status'] = 'BOUNDED_METADATA_OBSERVED'
    except urllib.error.HTTPError as error:
        row['http_status'] = error.code
        row['headers'] = {key:error.headers.get(key) for key in headers}
        bounded = error.read(4097)
        if len(bounded) <= 4096:
            try:
                body = json.loads(bounded)
                if isinstance(body.get('message'), str):
                    row['message'] = body['message'][:500]
            except (ValueError, TypeError):
                row['message_parse_status'] = 'NOT_SMALL_JSON'
        row['status'] = 'HTTP_ERROR_STOP_NO_RETRY'
    except Exception as error:
        row['status'] = 'REQUEST_UNAVAILABLE_STOP_NO_RETRY'
        row['error_class'] = type(error).__name__
    result['requests'].append(row)
    if row['status'] != 'BOUNDED_METADATA_OBSERVED':
        break
print('P196_PROVIDER_ENDPOINT_METADATA_BEGIN')
print(json.dumps(result, sort_keys=True, separators=(',', ':')))
print('P196_PROVIDER_ENDPOINT_METADATA_END')
