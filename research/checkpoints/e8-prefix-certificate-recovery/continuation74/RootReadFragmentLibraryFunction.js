async function(c){
 const H=eval(load("RootRecoveryUtilitiesSource")),m=load(c.key+"LibraryManifest"),ps=load(c.key+"LibraryPages")||{},bs=load(c.key+"LibraryBodies")||{},cs=[];const fs=m.payloads||m.files;
 function check(name,ok){cs.push({name,pass:!!ok});if(!ok)throw Error(name);}
 const name=f=>f.name||f.path,parts=f=>f.fragments||(Array.isArray(f.parts)?f.parts:null)||(m.fragments||[]).filter(x=>x.payload===name(f)),all=fs.flatMap(parts),ids=[...new Set(all.map(x=>x.page_id||x.library_page_id))];
 const rr=await Promise.allSettled(ids.filter(id=>!ps[id]).map(async id=>{ps[id]=await tools.mcp__codex_apps__chatgpt_space_read_page({page_id:id,view:"editing",include_content:true});store(c.key+"LibraryPages",ps);}));for(const r of rr)if(r.status!=="fulfilled")throw r.reason;
 for(const f of fs){let textBody="";const p=f.pin||f,a=parts(f).slice().sort((x,y)=>x.part-y.part);if(typeof f.parts==="number")check(name(f)+" part count",a.length===f.parts);
  for(const z of a){const id=z.page_id||z.library_page_id,b=ps[id].structuredContent?.content?.blocks?.find(x=>x.id===(z.block_id||z.library_block_id));check(name(f)+" block "+z.part,!!b&&(z.block_hash?b.hash===z.block_hash:H.sha256(b.markdown)===z.markdown_sha256));const q=b.markdown.match(/\x60\x60\x60json\s*\n([\s\S]*?)\n\x60\x60\x60/);check(name(f)+" JSON "+z.part,!!q);const x=JSON.parse(q[1]),piece=x.text??x.text_chunk,fp=x.full_pin||x.whole_pin||x.pin,pp=z.piece_pin;
   check(name(f)+" identity "+z.part,x.payload===name(f)&&x.part===z.part&&fp.git_blob===p.git_blob&&fp.sha256===p.sha256&&fp.bytes===p.bytes);
   check(name(f)+" offsets "+z.part,z.start_char===textBody.length&&x.start_char===z.start_char&&x.end_char===z.end_char&&piece.length===z.end_char-z.start_char);
   check(name(f)+" piece "+z.part,H.sha256(piece)===pp.sha256&&H.utf8(piece).length===pp.bytes&&x.piece_pin.git_blob===pp.git_blob);textBody+=piece;
  }
  check(name(f)+" full bytes",H.utf8(textBody).length===p.bytes);check(name(f)+" full SHA",H.sha256(textBody)===p.sha256);bs[name(f)]=textBody;
 }
 store(c.key+"LibraryBodies",bs);const v={files:fs.length,bytes:fs.reduce((n,f)=>n+(f.pin||f).bytes,0),fragments:all.length,pages:ids.length,checks:cs};store(c.key+"LibraryVerification",v);return{files:v.files,bytes:v.bytes,fragments:v.fragments,pages:v.pages,checks:cs.length};
}