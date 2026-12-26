async function publish(c){
 const H=eval(load("RootRecoveryUtilitiesSource")),repo="taco-jpg/p196-algorithm",txt=JSON.stringify(c.report,null,2)+"\n",save=eval("("+load("CreateVerifiedTextBlobFunction")+")");
 const pin=await save(txt);store(c.key+"RootAcceptance",c.report);store(c.key+"RootAcceptanceText",txt);store(c.key+"RootAcceptancePin",pin);
 const rb=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:repo,blob_sha:pin.git_blob});if(rb.structuredContent?.content!==txt)throw Error("Root Git readback");
 const page=await tools.mcp__codex_apps__chatgpt_space_create_page({title:c.title,idempotency_key:"p196-"+c.key+"-"+pin.git_blob,initial_blocks:["# "+c.title,"```json\n"+JSON.stringify({path:"ROOT_ACCEPTANCE.json",text:txt})+"\n```"]});
 const id=page.structuredContent?.metadata?.page_id;if(!id)throw Error("Missing Library page");store(c.key+"LibraryPageId",id);
 const pr=await tools.mcp__codex_apps__chatgpt_space_read_page({page_id:id,view:"editing",include_content:true});let exact=false;for(const b of pr.structuredContent?.content?.blocks||[]){const m=(b.markdown||"").match(/```json\s*\n([\s\S]*?)\n```/);if(m){const x=JSON.parse(m[1]);if(x.path==="ROOT_ACCEPTANCE.json"&&x.text===txt)exact=true;}}if(!exact)throw Error("Root Library readback");store(c.key+"LibraryExact",true);
 const receipt={schema:"e8-root-original-output-library-custody-v1",page_id:id,root:pin,complete_readback_exact:true,sharing_changes:false};const rp=await save(JSON.stringify(receipt,null,2)+"\n");store(c.key+"LibraryReceiptPin",rp);
 const tr=H.unwrap(await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:c.output_tree,tree_elements:[{path:c.cp+"/ROOT_ACCEPTANCE.json",mode:"100644",type:"blob",sha:pin.git_blob},{path:c.cp+"/ROOT_LIBRARY_CUSTODY.json",mode:"100644",type:"blob",sha:rp.git_blob},...(c.attachments||[])]}));store(c.key+"PublicationTree",tr.sha);
 const co=H.unwrap(await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:c.parent,tree_sha:tr.sha,message:c.message}));store(c.key+"PublicationCommit",co.sha);
 const ref=H.unwrap(await tools.mcp__codex_apps__github_update_ref({repository_full_name:repo,branch_name:c.branch,sha:co.sha,expected_sha:c.parent,force:false}));store(c.key+"PublicationRef",ref);store(c.key+"PublicationBranch",c.branch);
 return {commit:co.sha,tree:tr.sha,branch:c.branch,root:pin,library:id,library_receipt:rp};
}
