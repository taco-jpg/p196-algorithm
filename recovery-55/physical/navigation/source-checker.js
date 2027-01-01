return function(H,T,inputRaw,externalByRole){
"use strict";
const checks=[],models=[];
function need(ok,label){if(!ok)throw Error(label);checks.push(label);}
function same(a,b){
 if(a===b)return true;
 if(a===null||b===null||typeof a!==typeof b)return false;
 if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>same(v,b[i]));
 if(typeof a!=="object")return false;
 const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();
 return same(ak,bk)&&ak.every(k=>same(a[k],b[k]));
}
const I=JSON.parse(inputRaw);
need(H.pin(inputRaw).git_blob==="a23fc00eef6905ae3d6539ac21f1b9919e8fecc9","Exact complete input");
need(I.schema==="p196.navigation-restoration-repair.complete-input.v1","Input schema");
need(I.base.commit==="09ba20ed4e311a3aff58ee99c63c56d46b18230f"&&I.base.tree==="4786488432d04cc2d9b09577772a367b4ee2fea9"&&I.base.files===121874,"Exact base");
const raw={};
for(const [role,record] of Object.entries(I.records)){
 need(typeof record.complete_utf8==="string"&&same(H.pin(record.complete_utf8),record.identity),"Whole input "+role);
 raw[role]=record.complete_utf8;
}
need(same(Object.keys(externalByRole).sort(),Object.keys(I.external_roles).sort()),"Exact external roles");
for(const [role,pin] of Object.entries(I.external_roles)){
 need(typeof externalByRole[role]==="string"&&same(H.pin(externalByRole[role]),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}),"Whole external "+role);
 raw[role]=externalByRole[role];
}
const commit=JSON.parse(raw["base-commit.json"]);
need(commit.sha===I.base.commit&&commit.tree.sha===I.base.tree&&same(commit.parents.map(p=>p.sha),["07f80453869d3ddc8a6612655add77908eef20e5"]),"Whole native commit and sole parent");
const recipe=JSON.parse(raw["recipe.json"]),pairDoc=JSON.parse(raw["pairs.json"]);
need(pairDoc.base===I.base.commit&&pairDoc.pairs.length===6&&recipe.pairs.length===6,"Exact six pairs");
const OLD="reproduction/original-snapshots/d249-to-cb552/",NEW="reproduction/verification/original-snapshots/d249-to-cb552/";
need(recipe.old_prefix===OLD&&recipe.new_prefix===NEW,"Exact route prefixes");
function applyRecipe(before,rules){
 const spans=[];
 for(const rule of rules){
  let p=0,count=0;
  while(true){const at=before.indexOf(rule.before,p);if(at<0)break;
   spans.push({offset_chars:at,offset_bytes:H.utf8(before.slice(0,at)).length,before:rule.before,after:rule.after});
   count++;p=at+rule.before.length;
  }
  need(count===rule.count,"Exact replacement occurrence count");
 }
 spans.sort((a,b)=>a.offset_chars-b.offset_chars);
 let at=0,after="",delta=0;
 for(const s of spans){
  need(s.offset_chars>=at,"Nonoverlapping spans");
  after+=before.slice(at,s.offset_chars)+s.after;
  s.after_offset_chars=s.offset_chars+delta;
  s.after_offset_bytes=H.utf8(after).length-H.utf8(s.after).length;
  delta+=s.after.length-s.before.length;at=s.offset_chars+s.before.length;
 }
 after+=before.slice(at);
 return{after,spans};
}
const pairs={};
for(let n=0;n<6;n++){
 const p=pairDoc.pairs[n],r=recipe.pairs[n];
 need(p.role===r.role&&p.source===r.source&&p.destination===r.destination,"Exact role and path pair "+n);
 need(same(H.pin(p.before.complete_utf8),p.before.identity)&&same(H.pin(p.after.complete_utf8),p.after.identity),"Whole pair identities "+p.role);
 const made=applyRecipe(p.before.complete_utf8,r.changes);
 need(made.after===p.after.complete_utf8&&same(made.spans,p.spans),"Exact complete forward "+p.role);
 let restored=p.after.complete_utf8;
 for(const s of p.spans.slice().reverse()){
  need(restored.slice(s.after_offset_chars,s.after_offset_chars+s.after.length)===s.after,"Inverse selected preimage "+p.role);
  need(H.utf8(p.after.complete_utf8.slice(0,s.after_offset_chars)).length===s.after_offset_bytes,"Inverse byte coordinate "+p.role);
  restored=restored.slice(0,s.after_offset_chars)+s.before+restored.slice(s.after_offset_chars+s.after.length);
 }
 need(restored===p.before.complete_utf8,"Whole original inverse "+p.role);
 pairs[p.role]=p;
}
need(pairDoc.pairs.reduce((n,p)=>n+p.spans.length,0)===69,"Exactly 69 source spans");
need(pairs.restore.spans.length===1&&pairs.restore.spans[0].before==="default=Path(__file__).resolve().parents[3]"&&pairs.restore.spans[0].after==="default=Path(__file__).resolve().parents[4]","Restoration caller-only change");
need(pairs.restore.after.complete_utf8.includes('Path(__file__).with_name("files.json")'),"Sibling map lookup retained");
need(pairs.OPEN.spans.length===1&&pairs["intake-README"].spans.length===1&&pairs["intake-STATUS"].spans.length===1,"Only three maintained incoming links");
const audit=pairs.audit;
need((audit.before.complete_utf8.match(/\p{Script=Han}/gu)||[]).length===53&&(audit.before.complete_utf8.match(/和/g)||[]).length===53,"All 53 original Han conjunctions");
need(!/\p{Script=Han}/u.test(audit.after.complete_utf8),"Complete English audit afterbody");
need(audit.spans.filter(s=>s.before==="和"&&s.after==="and").length===53&&audit.spans.length===59,"53 conjunctions and six scope edits");
function links(s){return [...s.matchAll(/\]\(([^)]+)\)/g)].map(m=>m[1]);}
need(same(links(audit.before.complete_utf8),links(audit.after.complete_utf8)),"Every audit receipt link remains literal");
for(const s of audit.spans){
 const old=s.before.match(/\b[0-9][0-9,]*\b/g)||[],after=s.after.match(/\b[0-9][0-9,]*\b/g)||[];
 let at=0;for(const token of old){at=after.indexOf(token,at);need(at>=0,"Original numerical claim preserved");at++;}
}
need(audit.after.complete_utf8.includes("e879d8e 6,905-module scope is historical")&&audit.after.complete_utf8.includes("in that original snapshot; no single full 6,905-module execution is claimed.")&&audit.after.complete_utf8.includes("their completion is not asserted here."),"Historical scope without new acceptance");
const manifest=JSON.parse(raw["language-manifest.json"]);
need(manifest.schema===1&&Array.isArray(manifest.exceptions)&&!manifest.exceptions.some(x=>JSON.stringify(x).includes("docs/audit/README.md")),"No prior audit README language exception");
need(raw["language.py"].includes('".md", ".markdown", ".mdx"')&&raw["language.py"].includes('CJK text in English documentation'),"Literal language contract");
need(raw["layout.py"].includes('{"overview", "verification"}')&&raw["layout.py"].includes('RESEARCH_ROOTS = {"reports", "results", "calculation", "research", "reproduction"}'),"Literal layout boundary");
need(raw["AGENTS.md"].includes("Write maintained documentation, generated pages, new code comments/docstrings, and publication text in English."),"Repository documentation contract");
need(raw["current-core.py"].includes('need(path not in seen and path != MAP_PATH, "Duplicate/self-map extension")')&&raw["current-core.py"].includes('seen.add(destination)')&&raw["current-core.py"].includes('need(same_tuple(before, after), "Extension relocation must preserve the complete tuple")'),"Original same-stage/literal-R guards");
need(raw["current-core.py"].includes('need(op["path"] not in v["additions"],')&&raw["current-core.py"].includes('"Declared owner relocation requires a separately reviewed ownership transformation"'),"Original declared-addition guard retained");
need(raw["CLI.py"].includes('and stage.get("physical_adoption") is not None'),'Real extension admission still requires adoption');
const owner=JSON.parse(raw["owner-extension.json"]);
need(owner.schema==="p196.public-manifest-binding-cli.v1.extension"&&owner.selection_status==="ROOT_SELECTED_PUBLIC_PHYSICAL_TRANSITION"&&owner.physical_adoption!==null,"Existing adopted A-owner record");
const map=JSON.parse(raw["files.json"]);
need(map.schema==="p196.exact-original-version-resolver.v1"&&map.contents.length===2577&&map.versions.length===4409&&same(map.counts,{versions:4409,distinct_contents:2577,beforeimages:11}),"Whole literal resolver map domain");
need(!raw["files.json"].includes(OLD),"Map has no package-self path to rewrite");
const originalForest={};
for(const [role,record] of Object.entries(I.records)){
 if(!role.startsWith("tree:"))continue;
 const path=role.slice(5),v=JSON.parse(record.complete_utf8);
 need(v.truncated!==true&&Array.isArray(v.tree)&&T(H,v.tree).sha===v.sha,"Whole native provider "+path);
 originalForest[path]=v.tree.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha,...(x.type==="blob"?{size:x.size}:{})}));
}
need(Object.keys(originalForest).length===9&&T(H,originalForest[""]).sha===I.base.tree,"Nine-directory exact base closure");
function parent(path){const i=path.lastIndexOf("/");return i<0?"":path.slice(0,i);}
function basename(path){return path.slice(path.lastIndexOf("/")+1);}
function tuple(entry){return{mode:entry.mode,type:entry.type,git_blob:entry.sha,bytes:entry.size};}
function leaf(forest,path){const e=(forest[parent(path)]||[]).find(e=>e.path===basename(path));if(!e||e.type!=="blob")throw Error("Missing complete leaf "+path);return e;}
for(const path of Object.keys(originalForest).filter(Boolean)){
 const pe=(originalForest[parent(path)]||[]).find(e=>e.path===basename(path));
 need(pe&&pe.type==="tree"&&pe.sha===T(H,originalForest[path]).sha,"Complete parent provider join "+path);
}
need(same(originalForest["reproduction/original-snapshots"].map(e=>e.path),["d249-to-cb552"])&&originalForest[OLD.slice(0,-1)].length===3,"Entire removed package domain");
need(!originalForest.reproduction.some(e=>e.path==="verification"),"New verification parent absent");
const literalMoves=[];
for(const filename of ["README.md","files.json","restore.py"]){
 const path=OLD+filename,destination=NEW+filename,entry=leaf(originalForest,path),selected=owner.operations.filter(op=>op.path===path);
 need(selected.length===1&&selected[0].operation==="A"&&selected[0].before===null&&same(selected[0].after,tuple(entry)),"Exact prior A owner "+filename);
 const body=filename==="files.json"?raw["files.json"]:pairs[filename==="README.md"?"README":"restore"].before.complete_utf8;
 need(H.pin(body).git_blob===entry.sha&&H.pin(body).bytes===entry.size&&entry.mode==="100644","Current full source leaf "+filename);
 literalMoves.push({operation:"R",path,destination,before:tuple(entry),after:tuple(entry)});
}
for(const p of Object.values(pairs)){
 const entry=leaf(originalForest,p.source);
 need(entry.sha===p.before.identity.git_blob&&entry.size===p.before.identity.bytes&&entry.mode==="100644","Fresh pair source membership "+p.source);
}
function cloneForest(f){return Object.fromEntries(Object.entries(f).map(([k,v])=>[k,v.map(e=>({...e}))]));}
function changeLeaf(f,path,replacement,expectPresent){
 const parts=path.split("/");
 function walk(dir,i){
  if(!Object.hasOwn(f,dir))f[dir]=[];
  const entries=f[dir],name=parts[i],idx=entries.findIndex(e=>e.path===name);
  if(i===parts.length-1){
   if(expectPresent&&idx<0)throw Error("Mutation missing source");
   if(!expectPresent&&idx>=0)throw Error("Mutation destination exists");
   if(replacement===null)entries.splice(idx,1);
   else if(idx>=0)entries[idx]={path:name,...replacement};
   else entries.push({path:name,...replacement});
  }else{
   if(idx>=0&&entries[idx].type!=="tree")throw Error("Non-directory ancestor");
   const child=dir?dir+"/"+name:name;
   if(idx>=0&&!Object.hasOwn(f,child))throw Error("Unprovided changed ancestor");
   walk(child,i+1);
   if(f[child].length===0){if(idx>=0)entries.splice(idx,1);delete f[child];}
   else{
    const e={path:name,mode:"040000",type:"tree",sha:T(H,f[child]).sha};
    if(idx>=0)entries[idx]=e;else entries.push(e);
   }
  }
 }
 walk("",0);
}
function applyStage(f,ops){
 const seen=new Set();
 for(const op of ops){
  if(seen.has(op.path))throw Error("Duplicate/self-map extension");
  seen.add(op.path);
  const got=tuple(leaf(f,op.path));
  if(!same(got,op.before))throw Error("Exact operation before tuple");
  if(op.operation==="R"){
   if(seen.has(op.destination))throw Error("Extension relocation destination");
   seen.add(op.destination);
   if(!same(op.before,op.after))throw Error("Extension relocation must preserve the complete tuple");
   changeLeaf(f,op.path,null,true);
   changeLeaf(f,op.destination,{mode:op.after.mode,type:"blob",sha:op.after.git_blob,size:op.after.bytes},false);
  }else if(op.operation==="M"){
   if(same(op.before,op.after))throw Error("Extension modification preimage");
   changeLeaf(f,op.path,{mode:op.after.mode,type:"blob",sha:op.after.git_blob,size:op.after.bytes},true);
  }else throw Error("Unsupported finite operation");
 }
 return f;
}
const moved=applyStage(cloneForest(originalForest),literalMoves);
const edits=Object.values(pairs).map(p=>({operation:"M",path:p.destination,before:{mode:"100644",type:"blob",git_blob:p.before.identity.git_blob,bytes:p.before.identity.bytes},after:{mode:"100644",type:"blob",git_blob:p.after.identity.git_blob,bytes:p.after.identity.bytes}}));
const final=applyStage(cloneForest(moved),edits);
const middleRoot=T(H,moved[""]).sha,finalRoot=T(H,final[""]).sha;
need(middleRoot!==I.base.tree&&finalRoot!==middleRoot,"Distinct intermediate and final native roots");
const undoneM=applyStage(cloneForest(final),edits.slice().reverse().map(op=>({...op,before:op.after,after:op.before})));
need(T(H,undoneM[""]).sha===middleRoot,"Complete six-M native inverse");
const undone=applyStage(undoneM,literalMoves.slice().reverse().map(op=>({...op,path:op.destination,destination:op.path})));
need(T(H,undone[""]).sha===I.base.tree&&same(Object.keys(undone).sort(),Object.keys(originalForest).sort()),"Complete three-R native inverse");
for(const path of Object.keys(originalForest))need(T(H,undone[path]).sha===T(H,originalForest[path]).sha,"Every original directory restored "+path);
for(const e of originalForest[""]){
 if(["docs","reproduction"].includes(e.path))continue;
 need(same(e,final[""].find(x=>x.path===e.path)),"Literal unaffected root "+e.path);
}
need(final[""].find(e=>e.path==="lean").sha==="5fa6e4f639ddea7b55ff360eb034c0b1af605d3f","Entire native source tree literal");
need(final[""].find(e=>e.path==="tools").sha==="69276370932f7978e7c5a733e96c26ddfa031b59","Entire tools tree literal");
need(same(tuple(leaf(final,NEW+"files.json")),tuple(leaf(originalForest,OLD+"files.json"))),"Whole resolver map literal after relocation");
function diff(a,b,path=""){
 const aa=new Map((a[path]||[]).map(e=>[e.path,e])),bb=new Map((b[path]||[]).map(e=>[e.path,e])),out=[];
 for(const name of [...new Set([...aa.keys(),...bb.keys()])].sort()){
  const x=aa.get(name),y=bb.get(name),full=path?path+"/"+name:name;
  if(x&&y&&x.type===y.type&&x.mode===y.mode&&x.sha===y.sha)continue;
  if((!x||x.type==="tree")&&(!y||y.type==="tree")){
   if(x&&!a[full]||y&&!b[full])throw Error("Incomplete changed subtree "+full);
   out.push(...diff(a,b,full));
  }else{
   if(x?.type==="tree"||y?.type==="tree")throw Error("Unexpected file/directory change");
   out.push({operation:x?(y?"M":"D"):"A",path:full,before:x?tuple(x):null,after:y?tuple(y):null});
  }
 }
 return out;
}
const delta1=diff(originalForest,moved),delta2=diff(moved,final),delta=diff(originalForest,final);
function counts(d){return Object.fromEntries(["A","M","D"].map(k=>[k,d.filter(x=>x.operation===k).length]));}
need(same(counts(delta1),{A:3,M:0,D:3}),"Literal move physical delta");
need(same(counts(delta2),{A:0,M:6,D:0}),"Six content modifications physical delta");
need(same(counts(delta),{A:3,M:4,D:3}),"Combined exact physical path delta");
need(same(delta.filter(x=>x.operation==="M").map(x=>x.path).sort(),["docs/OPEN_PROBLEMS.md","docs/audit/README.md","docs/history/intakes/d249-to-cb552/README.md","docs/history/intakes/d249-to-cb552/STATUS.md"].sort()),"Exact maintained document domain");
function normal(base,relative){
 const parts=(base?base.split("/"):[]).concat(relative.split("/")),result=[];
 for(const p of parts){if(p==="."||p==="")continue;if(p===".."){if(!result.length)throw Error("Path escape");result.pop();}else result.push(p);}
 return result.join("/");
}
const oldReadmeLinks=links(pairs.README.before.complete_utf8),newReadmeLinks=links(pairs.README.after.complete_utf8);
need(oldReadmeLinks.length===3&&newReadmeLinks.length===3,"Three resolver guide links");
for(let n=0;n<3;n++)need(normal(parent(pairs.README.source),oldReadmeLinks[n])===normal(parent(pairs.README.destination),newReadmeLinks[n]),"Relocated relative link retains target "+n);
for(const role of ["OPEN","intake-README","intake-STATUS"]){
 const p=pairs[role],s=p.spans[0];
 need(normal(parent(p.source),s.before)===OLD+"README.md"&&normal(parent(p.destination),s.after)===NEW+"README.md","Current incoming link exact destination "+role);
}
const commandBefore=[...pairs.README.before.complete_utf8.matchAll(/python3 ([^ ]+)([^\n]*)/g)].map(m=>[m[1],m[2]]);
const commandAfter=[...pairs.README.after.complete_utf8.matchAll(/python3 ([^ ]+)([^\n]*)/g)].map(m=>[m[1],m[2]]);
need(commandBefore.length===3&&commandAfter.length===3&&commandAfter.every((r,n)=>r[0]===NEW+"restore.py"&&r[1]===commandBefore[n][1]),"Three literal command argument tails");
function repoParent(path,index){return path.split("/").slice(0,-index-1).join("/");}
for(const checkout of ["checkout","work/nested/repository","external/safe-checkout"]){
 need(repoParent(checkout+"/"+OLD+"restore.py",3)===checkout&&repoParent(checkout+"/"+NEW+"restore.py",4)===checkout,"Qualified default-root path model "+checkout);
 models.push("Default-root path model: "+checkout);
}
function refused(f,label){let rejected=false;try{f();}catch(e){rejected=true;}need(rejected,label);models.push(label);}
refused(()=>applyStage(cloneForest(originalForest),literalMoves.concat(edits)),"Same-stage R plus destination M remains refused");
refused(()=>applyStage(cloneForest(originalForest),[{...literalMoves[0],after:{...literalMoves[0].after,bytes:literalMoves[0].after.bytes+1}}]),"Changed-body R remains refused");
refused(()=>applyStage(cloneForest(originalForest),[{...literalMoves[0],destination:OLD+"files.json"}]),"Existing destination remains refused");
refused(()=>applyStage(cloneForest(moved),[{...edits[0],before:{...edits[0].before,git_blob:"0".repeat(40)}}]),"Incorrect M predecessor remains refused");
need(OLD.split("/")[1]!=="verification"&&NEW.split("/")[1]==="verification","All three new paths enter the existing verification layout");
need(same(I.restrictions,{root_ref_actions:false,native_execution:false,current_native_acceptance:false,raw_preservation_map_write:false,math_changes:false,generated_catalog_edits:false}),"No ungranted action or mathematical claim");
function recipes(f,previous){
 return Object.keys(f).filter(path=>!previous[path]||T(H,f[path]).sha!==T(H,previous[path]).sha).sort((a,b)=>b.split("/").length-a.split("/").length||a.localeCompare(b)).map(path=>({path,sha:T(H,f[path]).sha,entries:f[path].map(e=>({...e})),complete_immediate_tree:true}));
}
const result={
schema:"p196.navigation-restoration-repair.result.v1",
status:"PASS_SOURCE_AND_COMPUTED_NATIVE_TREE_ONLY",
input:H.pin(inputRaw),checks:checks.length,qualified_javascript_models:models,
base:I.base,intermediate_tree:middleRoot,final_tree:finalRoot,final_files:I.base.files,
physical_delta:counts(delta),logical_delta:{literal_R:3,M_after_relocation:6},
pair_spans:69,original_map:H.pin(raw["files.json"]),
audit_language:{original_conjunctions:53,after_han_characters:0,underlying_receipts_modified:false},
native_lean_tree:"5fa6e4f639ddea7b55ff360eb034c0b1af605d3f",
owner_scope:"The three source files are exact adopted post-baseline A owners. Original-raw-map ownership admission remains governed by the literal core guard; no current declared-addition rewrite or baseline-owner override is selected.",
stages:[
{index:1,source:{commit:I.base.commit,tree:I.base.tree},target:{commit:null,tree:middleRoot},physical_adoption:null,selection_status:"UNSELECTED_COMPUTED_LITERAL_RELOCATIONS",operations:literalMoves,complete_tree_recipes:recipes(moved,originalForest),removed_empty_directories:["reproduction/original-snapshots/d249-to-cb552","reproduction/original-snapshots"],note:"Inert intermediate tree only; the relocated script and guide require stage 2 before a usable restoration interface is published."},
{index:2,source:{commit:null,tree:middleRoot},target:{commit:null,tree:finalRoot},physical_adoption:null,selection_status:"UNSELECTED_COMPUTED_CONTENT_CORRECTIONS",operations:edits,complete_tree_recipes:recipes(final,moved)}
],
combined_path_delta:delta,whole_native_inverse:true,whole_source_inverses:true,
unchanged_old_leaves:121867,source_status:"No Lean declaration, registry, verifier, source map record, archived result or proof status is changed.",
pending:I.pending_gates,
runtime:{python:null,layout:null,references:null,preservation:null,language:null,restore_verify:null,native:null},
root_actions:{commits_created:0,refs_updated:0,original_actions_requests:0},
checks_log:checks
};
return result;
};