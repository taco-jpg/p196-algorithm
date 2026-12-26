def api(relative, token):
    need(relative.startswith(('git/commits/', 'actions/runs')), 'Only dispatch metadata API')
    request = urllib.request.Request(
        'https://api.github.com/repos/' + REPOSITORY + '/' + relative,
        headers={'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
                 'X-GitHub-Api-Version': '2022-11-28'})
    try:
        with urllib.request.build_opener(NoRedirect).open(request, timeout=60) as response:
            raw = response.read((8 << 20) + 1)
    except urllib.error.HTTPError as error:
        selected_headers = {}
        for name in ('X-RateLimit-Limit', 'X-RateLimit-Remaining', 'X-RateLimit-Used',
                     'X-RateLimit-Reset', 'Retry-After'):
            value = error.headers.get(name) if error.headers is not None else None
            selected_headers[name] = (int(value) if type(value) is str and
                                      re.fullmatch('[0-9]{1,20}', value) is not None else None)
        metadata = {
            'relative_endpoint': relative,
            'http_status': error.code,
            'selected_numeric_headers': selected_headers,
            'error_json_read_limit_bytes': 4096,
            'error_json_bytes_read': None,
            'provider_message': None,
            'provider_message_truncated': False,
            'error_json_read_or_parse_error_class': None,
        }
        try:
            error_raw = error.read(4096)
            metadata['error_json_bytes_read'] = len(error_raw)
            error_json = json.loads(error_raw.decode('utf-8'))
            message = error_json.get('message') if type(error_json) is dict else None
            if type(message) is str:
                message = message.replace(token, '<redacted>') if token else message
                message = re.sub(r'(?i)\b(?:gh[pousr]_[A-Za-z0-9_]+|github_pat_[A-Za-z0-9_]+)\b',
                                 '<redacted>', message)
                message = re.sub(r'(?i)\b(?:bearer|authorization|token)\s*[:=]?\s*[^\s,;]+',
                                 '<redacted>', message)
                message = re.sub(r'(?i)https?://[^\s<>"]+', '<url omitted>', message)
                message = ''.join(c if c.isprintable() else ' ' for c in message)
                metadata['provider_message_truncated'] = len(message) > 500
                metadata['provider_message'] = message[:500]
        except Exception as read_error:
            metadata['error_json_read_or_parse_error_class'] = type(read_error).__name__
        error.p196_http_metadata = metadata
        raise
    need(len(raw) <= (8 << 20), 'Bounded metadata response')
    return json.loads(raw)

