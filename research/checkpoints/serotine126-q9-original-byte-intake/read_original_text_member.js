async function readOriginalTextMember(p, tools, load, store, H, D) {
  const prefix="q9OriginalIntake_member_", key=prefix+p;
  const pin=load("q9OriginalIntake_members").members[p];
  if(!pin || pin.bytes>300000) throw new Error("Unbounded or unknown original text member: "+p);
  let s=load(key), fetched=false, reusedFrom=null, returnedSha=null;
  if(s===undefined) {
    for(const other of load("q9OriginalIntake_smallTextPaths")||[]) {
      const q=load("q9OriginalIntake_members").members[other];
      if(q && q.git_blob===pin.git_blob && load(prefix+other)!==undefined) {
        s=load(prefix+other); reusedFrom=other; break;
      }
    }
    if(s===undefined) {
      const r=await tools.mcp__codex_apps__github_fetch_file({
        repository_full_name:"taco-jpg/p196-algorithm",
        ref:load("q9OriginalIntake_carrier"),
        path:load("q9OriginalIntake_prefix")+"/"+pin.carrier_path,encoding:"utf-8"
      });
      if(r.isError || !r.structuredContent)throw new Error("Original text read failed: "+p);
      s=r.structuredContent.content; returnedSha=r.structuredContent.sha; fetched=true;
      store(key,s);
    }
  }
  store(key,s);
  const got=H.pin(s);
  const crc=D.crcFinish(D.crcUpdate(0xffffffff,H.utf8(s))).toString(16).padStart(8,"0");
  if(got.bytes!==pin.bytes || got.sha256!==pin.sha256 || got.git_blob_sha1!==pin.git_blob ||
     (returnedSha!==null && returnedSha!==pin.git_blob) || crc!==pin.crc32) {
    throw new Error("Original member identity mismatch: "+p);
  }
  const record={commit:load("q9OriginalIntake_carrier"),
    path:load("q9OriginalIntake_prefix")+"/"+pin.carrier_path,...got,crc32:crc};
  store(key+"_record",record);
  if(p.endsWith(".json")) store(key+"_json",JSON.parse(s));
  const paths=load("q9OriginalIntake_smallTextPaths")||[];
  if(!paths.includes(p)){paths.push(p);store("q9OriginalIntake_smallTextPaths",paths);}
  if(reusedFrom)store(key+"_alias",{same_git_blob_as:reusedFrom,no_second_body_fetch:true});
  return {path:p,record,fetched,reusedFrom};
}
