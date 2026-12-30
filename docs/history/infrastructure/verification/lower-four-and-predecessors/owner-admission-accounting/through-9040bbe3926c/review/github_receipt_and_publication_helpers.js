const unwrap = r => { if(r.isError) throw Error(r.content?.filter(c=>c.type==="text").map(c=>c.text).join("\n")??JSON.stringify(r)); if(r.structuredContent)return r.structuredContent; const t=r.content?.filter(c=>c.type==="text").map(c=>c.text).join("\n");try{return JSON.parse(t)}catch{return t}};
const base64 = ({decode(s){const a="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/", out=[];if(s.length%4||!/^[A-Za-z0-9+/]*={0,2}$/.test(s))throw Error("invalid base64");for(let i=0;i<s.length;i+=4){const x=a.indexOf(s[i]),y=a.indexOf(s[i+1]),z=s[i+2]==="="?0:a.indexOf(s[i+2]),w=s[i+3]==="="?0:a.indexOf(s[i+3]);out.push((x<<2)|(y>>4));if(s[i+2]!=="=")out.push(((y&15)<<4)|(z>>2));if(s[i+3]!=="=")out.push(((z&3)<<6)|w);}const b=new Uint8Array(out);if(this.encode(b)!==s)throw Error("noncanonical base64");return b;},encode(b){const a="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];for(let i=0;i<b.length;i+=3){const x=b[i],y=i+1<b.length?b[i+1]:0,z=i+2<b.length?b[i+2]:0;out.push(a[x>>2],a[((x&3)<<4)|(y>>4)],i+1<b.length?a[((y&15)<<2)|(z>>6)]:"=",i+2<b.length?a[z&63]:"=");}return out.join("");},utf8(b){const out=[];for(let i=0;i<b.length;){const x=b[i++];let c;if(x<128)c=x;else if((x&224)===192)c=((x&31)<<6)|(b[i++]&63);else if((x&240)===224)c=((x&15)<<12)|((b[i++]&63)<<6)|(b[i++]&63);else c=((x&7)<<18)|((b[i++]&63)<<12)|((b[i++]&63)<<6)|(b[i++]&63);out.push(String.fromCodePoint(c));}return out.join("");}});
function decimalAdd(x,y){const n=Math.max((x.split(".")[1]||"").length,(y.split(".")[1]||"").length);const cv=s=>{const[a,b=""]=s.split(".");return BigInt(a+b.padEnd(n,"0"))};const s=(cv(x)+cv(y)).toString().padStart(n+1,"0");return n?s.slice(0,-n)+"."+s.slice(-n):s;}
async function publishEntries(U,entries,message,key){
 const repo="taco-jpg/p196-algorithm";
 const read=async url=>{const r=U(await tools.mcp__codex_apps__github_fetch({url}));return typeof r.content==="string"?JSON.parse(r.content):r;};
 const ref=await read("https://api.github.com/repos/"+repo+"/git/ref/heads/main"),parent=ref.object.sha,pc=await read("https://api.github.com/repos/"+repo+"/git/commits/"+parent);
 const t=U(await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:pc.tree.sha,tree_elements:entries}));
 const c=U(await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:parent,tree_sha:t.sha,message}));
 store(key,{parent,tree:t.sha,commit:c.sha,status:"COMMIT_CREATED_REF_NOT_YET_UPDATED",files:entries.length});
 const u=U(await tools.mcp__codex_apps__github_update_ref({repository_full_name:repo,branch_name:"main",expected_sha:parent,sha:c.sha,force:false}));
 const record={parent,tree:t.sha,commit:c.sha,status:u.success?"PUBLISHED":"REF_REJECTED_INSPECT_BEFORE_RETRY",files:entries.length};store(key,record);return record;
}
async function activatePrepared(U,p){
 const repo="taco-jpg/p196-algorithm",a=load(p+"_activation"),parent=load(p+"_activation_preparation");
 if(a.approved_preparation_commit!==parent)throw Error("Preparation mismatch");
 const entries=[{path:a.activation_path,mode:"100644",type:"blob",content:load(p+"_activation_text")},{path:a.claim_path,mode:"100644",type:"blob",content:load(p+"_claim_text")}];
 const t=U(await tools.mcp__codex_apps__github_create_tree({repository_full_name:repo,base_tree_sha:load(p+"_preparation_tree"),tree_elements:entries}));
 const c=U(await tools.mcp__codex_apps__github_create_commit({repository_full_name:repo,parent_sha:parent,tree_sha:t.sha,message:"Verify exact new source "+load(p+"_targets")[0].module+" once under permanent owner claim"}));
 const before={parent,tree:t.sha,commit:c.sha,activation_path:a.activation_path,claim_path:a.claim_path,status:"CREATED_BEFORE_REF_UPDATE"};store(p+"_activation_publication",before);
 const u=U(await tools.mcp__codex_apps__github_update_ref({repository_full_name:repo,branch_name:"main",expected_sha:parent,sha:c.sha,force:false}));
 const result={...before,status:u.success?"ACTIVATED":"REF_REJECTED_INSPECT_BEFORE_RETRY"};store(p+"_activation_publication",result);return result;
}
