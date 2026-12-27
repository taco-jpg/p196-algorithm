function reproduceAuthorPacket(files) {
  const I=JSON.parse(files["AUTHOR_INPUTS.json"]);
  const D=new Function(files["streaming_digests.js"]+"\nreturn makeStreamingDigests;")()();
  const hash=new Function("D",files["hash_text.js"]+"\nreturn hashText;")(D);
  const cache=new Map(),H=t=>{if(!cache.has(t))cache.set(t,hash(t));return cache.get(t);};
  const declarations=new Function(files["declarations.js"]+"\nreturn declarations;")();
  const check=new Function(files["check_source_packet.js"]+"\nreturn checkSourcePacket;")();
  return check(I,H,declarations);
}
