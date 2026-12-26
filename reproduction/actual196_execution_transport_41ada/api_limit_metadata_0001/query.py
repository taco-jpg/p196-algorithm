import json, os, urllib.request, urllib.error
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None
token = os.environ['GH_TOKEN']
request = urllib.request.Request('https://api.github.com/rate_limit',
    headers={'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
             'X-GitHub-Api-Version': '2022-11-28', 'User-Agent': 'p196-owned-rate-metadata'})
opener = urllib.request.build_opener(NoRedirect)
selected_headers = ['X-RateLimit-Limit', 'X-RateLimit-Remaining', 'X-RateLimit-Used',
                    'X-RateLimit-Reset', 'X-RateLimit-Resource', 'Retry-After']
result = {'schema':'p196-hosted-api-limit-metadata-v1',
          'source_commit':os.environ['GITHUB_SHA'], 'run_id':int(os.environ['GITHUB_RUN_ID']),
          'attempt':int(os.environ['GITHUB_RUN_ATTEMPT']),
          'repository':os.environ['GITHUB_REPOSITORY'],
          'endpoint':'https://api.github.com/rate_limit',
          'requests':1, 'compiler_calls':0, 'checker_calls':0,
          'restoration_calls':0, 'original_proof_log_reads':0, 'original_artifact_reads':0}
try:
    with opener.open(request, timeout=30) as response:
        raw = response.read(65537)
        result['http_status'] = response.status
        result['headers'] = {key:response.headers.get(key) for key in selected_headers}
        if len(raw) > 65536:
            result['status'] = 'BOUNDED_RESPONSE_REFUSED'
        else:
            body = json.loads(raw)
            allowed = ['limit', 'remaining', 'used', 'reset', 'resource']
            core = body.get('resources', {}).get('core', {})
            result['core'] = {key:core[key] for key in allowed if key in core}
            result['status'] = 'READ_ONLY_RATE_METADATA_OBSERVED'
except urllib.error.HTTPError as error:
    result['http_status'] = error.code
    result['headers'] = {key:error.headers.get(key) for key in selected_headers}
    result['status'] = 'RATE_METADATA_HTTP_ERROR'
except Exception as error:
    result['status'] = 'RATE_METADATA_UNAVAILABLE'
    result['error_class'] = type(error).__name__
print('P196_API_LIMIT_METADATA_BEGIN')
print(json.dumps(result, sort_keys=True, separators=(',', ':')))
print('P196_API_LIMIT_METADATA_END')
