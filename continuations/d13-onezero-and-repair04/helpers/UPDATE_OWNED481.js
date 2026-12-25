async function updateOwned481(key,body){
function un(r){while(r?.structuredContent)r=r.structuredContent;return r;}
const old=load("p196_issue481_body_current_text"),marker="<!-- D13 CURRENT HEAD END -->";
if(typeof body!=="string"||body.split(marker).length!==2||body.split(marker)[1]!==old.split(marker)[1])throw Error("Preserved historical tail required");
let live=un(await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/issues/comments/8036803738"}));if(typeof live.content==="string")live=JSON.parse(live.content);if(live.body!==old)throw Error("Owned comment changed; reconcile before mutation");
const id=await eval("("+load("p196_put_raw_helper")+")")(key,body);store("p196_issue481_pending_update_text",body);
await tools.mcp__codex_apps__github_update_issue_comment({repo_full_name:"taco-jpg/p196-algorithm",comment_id:8036803738,comment:body});
let rd=un(await tools.mcp__codex_apps__github_fetch({url:"https://api.github.com/repos/taco-jpg/p196-algorithm/issues/comments/8036803738"}));if(typeof rd.content==="string")rd=JSON.parse(rd.content);if(rd.body!==body)throw Error("Issue exact readback mismatch");
store("p196_issue481_latest_read",rd);store("p196_issue481_body_current_text",body);store("p196_issue481_body_current_identity",id);
const st=load("p196_cloud_state_working");st.issue481_latest={comment_id:8036803738,body:id,updated_at:rd.updated_at,exact_readback:true};store("p196_cloud_state_working",st);return{body:id,updated_at:rd.updated_at};
}
