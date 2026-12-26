async function saveLibraryOnly(c){
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
 const files=c.files.map(f=>({path:f.path,text:f.text,identity:{...G.textPin(f.text),Git_publication:f.Git_publication||"PENDING_RATE_LIMIT"}}));
 const digest=H.sha256(H.utf8(JSON.stringify(files.map(f=>({path:f.path,identity:f.identity}))))),prior=load(c.key+"LibraryOnlyResult");
 if(prior){if(prior.payload_digest!==digest)throw Error("Library-only key reuse with changed files");return prior;}
 const segments=[];for(const f of files){for(let i=0;i<f.text.length;i+=24000)segments.push({schema:"e8-complete-pending-git-payload-segment-v1",path:f.path,identity:f.identity,start_utf16:i,end_utf16:Math.min(i+24000,f.text.length),text:f.text.slice(i,i+24000)});}
 const pages=load(c.key+"LibraryOnlyPages")||[],out=[];
 for(let i=0;i<segments.length;i+=6){const idx=i/6,ss=segments.slice(i,i+6);let id=pages[idx]?.id;
 if(!id){const created=await tools.mcp__codex_apps__chatgpt_space_create_page({title:c.title+" — payload "+(idx+1),idempotency_key:"p196-"+c.key+"-"+digest+"-"+idx,initial_blocks:["# "+c.title+"\n\n"+c.status,...ss.map(s=>"```json\n"+JSON.stringify(s)+"\n```")]});id=created.structuredContent?.metadata?.page_id;if(!id)throw Error("Library-only Page ID missing");pages[idx]={id};store(c.key+"LibraryOnlyPages",pages);}
 const got=await tools.mcp__codex_apps__chatgpt_space_read_page({page_id:id,view:"editing",include_content:true}),blocks=got.structuredContent?.content?.blocks||[];
 for(const s of ss){let exact;for(const b of blocks){const match=(b.markdown||"").match(/```json\s*\n([\s\S]*?)\n```/);if(match){const x=JSON.parse(match[1]);if(x.path===s.path&&x.start_utf16===s.start_utf16&&JSON.stringify(x)===JSON.stringify(s)){exact={page_id:id,block_id:b.id,block_hash:b.hash,path:s.path,start_utf16:s.start_utf16,end_utf16:s.end_utf16,sha256:H.sha256(H.utf8(s.text))};break;}}}if(!exact)throw Error("Library-only exact full-body readback "+s.path);out.push(exact);}
 }
 const manifest={schema:"e8-complete-Library-custody-pending-git-v1",status:c.status,payload_digest:digest,files:files.map(f=>({path:f.path,identity:f.identity,segments:out.filter(s=>s.path===f.path)})),full_readback_exact:true,pages:pages.map(p=>p.id),Git_writes:0,proof_calls:0};
 const mt=JSON.stringify(manifest,null,2)+"\n",created=await tools.mcp__codex_apps__chatgpt_space_create_page({title:c.title+" — complete custody manifest",idempotency_key:"p196-"+c.key+"-"+digest+"-manifest",initial_blocks:["# "+c.title+"\n\n"+c.status,"```json\n"+JSON.stringify({path:"LIBRARY_CUSTODY_MANIFEST.json",text:mt})+"\n```"]}),mid=created.structuredContent?.metadata?.page_id;if(!mid)throw Error("Manifest Page missing");store(c.key+"LibraryOnlyManifestPage",mid);
 const mr=await tools.mcp__codex_apps__chatgpt_space_read_page({page_id:mid,view:"editing",include_content:true});if(!(mr.structuredContent?.content?.blocks||[]).some(b=>{const m=b.markdown?.match(/```json\s*\n([\s\S]*?)\n```/);return m&&JSON.parse(m[1]).text===mt;}))throw Error("Library manifest exact readback");
 const result={manifest_page:mid,pages:pages.map(p=>p.id),payload_digest:digest,payloads:files.length,payload_bytes:files.reduce((n,f)=>n+f.identity.bytes,0),segments:segments.length,full_readback_exact:true,Git_publication_pending:files.some(f=>f.identity.Git_publication==="PENDING_RATE_LIMIT")};
 store(c.key+"LibraryOnlyFiles",files);store(c.key+"LibraryOnlyManifest",manifest);store(c.key+"LibraryOnlyManifestText",mt);store(c.key+"LibraryOnlyResult",result);return result;
}
