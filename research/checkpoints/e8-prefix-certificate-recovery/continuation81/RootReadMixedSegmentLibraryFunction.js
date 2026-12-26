async function(c){
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),m=load(c.key+"LibraryManifest"),fs=c.files?(m.files||m.payloads).filter(f=>c.files.includes(f.path)):(m.files||m.payloads),ps=load(c.key+"LibraryPages")||{},bs=load(c.key+"LibraryBodies")||{},checks=[];
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));function check(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
 for(const reuse of c.reuse_keys||[])for(const[id,r]of Object.entries(load(reuse+"LibraryPages")||{}))if(!ps[id])ps[id]=r;
 const ids=[...new Set(fs.flatMap(f=>f.segments.map(s=>s.page_id)))],need=ids.filter(id=>!ps[id]);
 for(let i=0;i<need.length;i+=4){const group=need.slice(i,i+4),rs=await Promise.allSettled(group.map(async id=>{const r=await tools.mcp__codex_apps__chatgpt_space_read_page({page_id:id,view:"editing",include_content:true});const q=H.unwrap(r);if(!Array.isArray(q.content?.blocks))throw Error("Page missing full blocks "+id);ps[id]=r;return id;}));store(c.key+"LibraryPages",ps);for(let j=0;j<rs.length;j++)if(rs[j].status!=="fulfilled")throw Error(group[j]+": "+String(rs[j].reason));}
 for(const f of fs){const p=f.pin||{git_blob:f.git_blob,sha256:f.sha256,bytes:f.bytes};let t="";for(const s of f.segments){const q=H.unwrap(ps[s.page_id]),b=q.content.blocks.find(v=>v.id===s.block_id);check(f.path+" exact block "+s.block_id,!!b&&(!s.block_hash||b.hash===s.block_hash));const z=b.markdown.match(/```json\s*\n([\s\S]*?)\n```/);check(f.path+" complete JSON segment "+s.block_id,!!z);const x=JSON.parse(z[1]),a=s.start_character??s.utf16_start??s.start_utf16,e=s.end_character??s.utf16_end??s.end_utf16,v=x.text_chunk??x.text,expectedPath=s.retained_path||s.stored_path||f.stored_path||s.path||f.path,wp=x.whole_pin||x.pin;
 check(f.path+" segment identity "+s.block_id,x.path===expectedPath&&wp?.git_blob===p.git_blob&&wp?.sha256===p.sha256&&wp?.bytes===p.bytes);
 check(f.path+" exact contiguous offsets "+s.block_id,a===t.length&&typeof v==="string"&&v.length===e-a&&(x.start_character??x.utf16_start??x.start_utf16)===a&&(x.end_character??x.utf16_end??x.end_utf16)===e);
 check(f.path+" segment order "+s.block_id,(x.part_index??x.part)===s.part&&(x.part_count??x.parts??x.total)===(s.parts??s.total));
 const sh=s.segment_sha256||s.chunk_sha256||s.segment_pin?.sha256;if(sh)check(f.path+" segment SHA256 "+s.block_id,H.sha256(v)===sh);
 t+=v;}
 const whole=G.textPin(t);check(f.path+" whole Git SHA256 and bytes",eq(whole,p));if(f.character_length!==undefined)check(f.path+" whole character count",t.length===f.character_length);bs[f.path]=t;}
 const result={status:"COMPLETE_MIXED_SEGMENT_LIBRARY_RECONSTRUCTION_EXACT",files:fs.length,bytes:fs.reduce((a,f)=>a+(f.pin||f).bytes,0),segments:fs.reduce((a,f)=>a+f.segments.length,0),pages:ids.length,new_page_reads:need.length,checks};
 store(c.key+"LibraryBodies",bs);store(c.key+"LibraryVerification",result);return{status:result.status,files:result.files,bytes:result.bytes,segments:result.segments,pages:result.pages,checks:checks.length};
}
