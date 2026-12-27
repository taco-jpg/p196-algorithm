  const MAX_ORIGINAL_LOG_UTF8_BYTES=67108864;
  if(typeof log!=='string'||log.length>MAX_ORIGINAL_LOG_UTF8_BYTES)
    throw Error('Bounded original UTF8 log string required');
  let originalLogUtf8Bytes=0;
  for(const point of log) {
    const code=point.codePointAt(0);
    if(code>=0xD800&&code<=0xDFFF)throw Error('Original log has an unpaired surrogate');
    originalLogUtf8Bytes+=code<=0x7F?1:code<=0x7FF?2:code<=0xFFFF?3:4;
    if(originalLogUtf8Bytes>MAX_ORIGINAL_LOG_UTF8_BYTES)
      throw Error('Full original UTF8 log exceeds the frozen input cap');
  }
