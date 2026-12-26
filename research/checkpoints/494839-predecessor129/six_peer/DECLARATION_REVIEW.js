function reviewDeclarationIdentityChunk(chunk,cache,span,H,seen){
 let declarations=0,hashChecks=0;
 const eq=(x,y)=>x.git_blob===y.git_blob&&x.bytes===y.bytes&&x.sha256===y.sha256;
 for(const g of chunk.groups){
  const src=cache[g.path];if(!src||!eq(src.pin,g.source))throw Error("source "+g.path);
  const map=new Map(span(src.text).map(d=>[d.name,d]));
  for(const d of g.declarations){
   const key=g.path+"::"+d.name;if(seen[key])throw Error("duplicate "+key);
   const a=map.get(d.name);if(!a||a.kind!==d.kind||a.visibility!==d.visibility||!a.complete.startsWith(d.full_type))throw Error("declaration "+key);
   const body=a.complete.slice(d.full_type.length);
   for(const [text,pin] of [[a.complete,d.complete],[d.full_type,d.type],[body,d.body]]){if(!eq(H.pin(text),pin))throw Error("segment "+key);hashChecks++;}
   seen[key]=true;declarations++;
  }
 }
 return {declarations,hashChecks};
}