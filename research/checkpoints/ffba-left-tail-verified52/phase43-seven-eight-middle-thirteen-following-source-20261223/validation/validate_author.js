function validateMiddleThirteen(files,H,D){
 const checks=[];const ck=(label,pass,detail)=>checks.push({label,pass:!!pass,...(detail?{detail}: {})});
 const j=p=>JSON.parse(files[p]);
 const ident=j("source_identity.json"),filename="RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing.lean";
 const s=files[filename],pin=H.pin(s);
 ck("exact source bytes",pin.bytes===27482);ck("exact source SHA",pin.sha256==="f7e23220019f835eb1f9e60d729a515895294c03d5664ba3680b93ad43df0bca");
 ck("exact source Git",pin.git_blob_computed==="e9dd46487ffbaca1d414b4d224a40328e606ace6");
 ck("actual immutable source readback",ident.actual_git===pin.git_blob_computed&&ident.readback.fullExact);
 ck("no holes or source axioms",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(s));
 ck("two imports",s.split("\n").filter(x=>x.startsWith("import ")).length===2);
 ck("no generic supplier proof pasted",!/^theorem phase44_five_thirteen_sources/m.test(s));
 const decs=j("complete_new_declarations.json");
 ck("seven bodies",decs.filter(x=>x.kind==="theorem").length===7);
 ck("three definitions",decs.filter(x=>x.kind==="definition").length===3);
 ck("four audits",(s.match(/^#print axioms /gm)||[]).length===4);
 for(const d of decs){
  ck("whole declaration literal "+d.name,D.decl(s,d.name)===d.complete_text);
  ck("declaration SHA "+d.name,H.sha256(d.complete_text)===d.sha256);
  ck("declaration bytes "+d.name,H.bytes(d.complete_text)===d.bytes);
  ck("declaration header "+d.name,d.kind==="theorem"?d.header===d.complete_text.slice(0,d.complete_text.indexOf(":=")).trimEnd():d.header===d.complete_text);
 }
 ck("omega confined to private Nat-only section",!s.slice(s.indexOf("theorem middle_thirteen_following_rows")).includes("omega"));
 ck("private scalar has only Nat parameters",D.decl(s,"thirteen_following_scalar").slice(0,D.decl(s,"thirteen_following_scalar").indexOf(":=")).includes("(s p b c l : Nat)")&&!D.decl(s,"thirteen_following_scalar").includes("List"));
 const cs=j("project_contracts.json"),bank=j("full_project_sources.json"),stds=j("standard_contracts.json"),stdBank=j("full_standard_sources.json");
 ck("41 complete project contracts",cs.length===41);ck("17 full direct supplier files",Object.keys(bank).length===17);
 for(const c of cs){
  const t=bank[c.module]?.text;
  ck("full supplier present "+c.name,typeof t==="string");
  ck("exact complete contract "+c.name,typeof t==="string"&&t.slice(c.source_offset,c.source_offset+c.complete_contract.length)===c.complete_contract);
  ck("contract SHA "+c.name,H.sha256(c.complete_contract)===c.contract_identity.sha256);
  ck("supplier contract identity "+c.name,typeof t==="string"&&H.sha256(t)===c.full_source_identity.sha256);
 }
 const core=j("authority/core655.json");
 ck("current accepted authority655",core.accepted_count===655&&core.pairs.length===655);
 const sb=j("supplier_bindings.json");
 for(const b of sb){
  const t=bank[b.module].text,p=H.pin(t);
  ck("supplier SHA "+b.module,p.sha256===b.source.sha256);
  ck("supplier Git "+b.module,p.git_blob_computed===b.source.git_blob_computed);
  ck("supplier bytes "+b.module,p.bytes===b.source.bytes);
  if(b.accepted_pair){
   ck("exact accepted pair "+b.module,JSON.stringify(core.pairs[b.accepted_ordinal-1])===JSON.stringify(b.accepted_pair));
   ck("accepted source match "+b.module,b.accepted_pair.source_sha256===p.sha256);
  }else ck("pending supplier status "+b.module,b.status==="SOURCE_FULL_PEER_PASS_NATIVE_PENDING");
 }
 ck("eight accepted source bindings",sb.filter(x=>x.accepted_pair).length===8);
 for(const c of stds){
  const v=stdBank[c.full_source_path],t=typeof v==="string"?v:v?.text;
  ck("full Standard present "+c.qualified_name,typeof t==="string");
  ck("complete Standard excerpt "+c.qualified_name,typeof t==="string"&&t.includes(c.complete_text));
  ck("Standard SHA "+c.qualified_name,H.sha256(c.complete_text)===c.identity.sha256);
  ck("full Standard SHA "+c.qualified_name,typeof t==="string"&&H.sha256(t)===c.full_source_identity.sha256);
 }
 ck("28 Standard contracts",stds.length===28);ck("seven Standard source files",Object.keys(stdBank).length===7);
 const aliases=j("pure_aliases.json");
 for(const a of aliases){
  const def=bank[a.defining_module].text,tar=bank[a.target_module].text;
  ck("whole pure alias "+a.name,def.includes(a.complete_macro));
  ck("literal private target "+a.name,tar.includes(a.complete_target_body));
  ck("accepted655 target "+a.name,H.sha256(tar)==="7f4cd2bf82cf281f791251b89e84724d487fad261f607b71b13e0e012c44370e");
  ck("unchanged current432406 macro source "+a.name,H.sha256(def)==="432406ec58ac56cc0234160cbe5d44099ce369e1ec0abf0553ff0abb06ce8cda");
  ck("new-call scope "+a.name,a.use_in_new_source===s.includes(a.name));
 }
 const constructors=j("constructor_bindings.json");
 for(const c of constructors){
  const texts=Object.values(stdBank).map(x=>typeof x==="string"?x:x.text);
  ck("complete constructor "+c.name,texts.some(t=>t.includes(c.text)));
  ck("constructor SHA "+c.name,H.sha256(c.text)===c.identity.sha256);
 }
 const aliasesByName=Object.fromEntries(cs.map(c=>[c.name,c]));
 const expand=t=>{
  t=D.strip(t);const m=/^(\w+) Q$/.exec(t);
  if(m&&aliasesByName[m[1]]?.kind==="definition"){
   const q=aliasesByName[m[1]].complete_contract;
   return q.slice(q.indexOf(":=")+2).trim();
  }return t;
 };
 const project=(t,path)=>{
  for(const n of path.split(".").filter(Boolean)){
   let pair;for(let z=0;z<8;z++){try{pair=D.topAnd(t);break;}catch{const e=expand(t);if(e===t)throw Error("opaque projection "+t);t=e;}}
   if(!pair)throw Error("projection depth");t=pair[Number(n)-1];
  }return D.norm(t);
 };
 const layouts=j("actual_word_layouts.json");
 const startTypes={hKeep:"ElevenOneMiddleRemainingTrace Q",hMiddle:"ElevenOneMiddleActualTrace Q",hEarlierSources:"ElevenOneEarlierSources Q"};
 for(const p of layouts.projection_bindings){
  const i=p.term.indexOf("."),v=p.term.slice(0,i),path=p.term.slice(i);
  ck("typed projection "+p.term,project(startTypes[v],path)===D.norm(p.type));
 }
 const fields=t=>{
  t=t.slice(t.indexOf(",")+1).trim();const out=[];
  while(true){try{const p=D.topAnd(t);out.push(p[0]);t=p[1];}catch{out.push(t);return out;}}
 };
 const tr=D.decl(s,"MiddleThirteenFollowingTrace"),fs=fields(tr.slice(tr.indexOf(":=")+2));
 ck("36-field whole trace",fs.length===36&&layouts.fields.length===36);
 for(const f of layouts.fields)ck("complete field "+f.index,D.norm(fs[f.index-1])===D.norm(f.type));
 for(const[name,count]of[["SevenSevenEarlierTrace",44],["SevenEvenOpeningTrace",33]]){
  const t=aliasesByName[name].complete_contract;ck("complete consumed record "+name,fields(t.slice(t.indexOf(":=")+2)).length===count);
 }
 for(const p of j("physical_parent_preservation.json")){
  const body=D.decl(s,p.new_name),oldModule=Object.keys(bank).find(m=>m.endsWith("MiddleRemaining")),old=bank[oldModule].text;
  ck("whole parent result literal "+p.new_name,D.result(s,p.new_name).startsWith("(\n"+p.complete_old_return+"\n  ) ∧"));
  ck("same physical binders "+p.new_name,p.same_binders);
  ck("full old header exact "+p.new_name,D.decl(old,p.old_name).slice(0,D.decl(old,p.old_name).indexOf(":=")).trimEnd()===p.complete_old_header);
  ck("same parent call "+p.new_name,body.includes(p.actual_parent_call));
  ck("same earlier call "+p.new_name,body.includes(p.actual_earlier_call));
  const openingName=p.actual_earlier_call.split(" ")[0],header=aliasesByName[openingName].complete_contract;
  const result=D.result(bank[aliasesByName[openingName].module].text,openingName);
  ck("earlier physical projection "+p.new_name,project(result,p.earlier_projection)===D.norm("SevenSevenEarlierTrace Q"));
 }
 const adopt=j("adopted_peers/complete_adoption_checks.json");
 ck("all complete peer authentication checks pass",adopt.failed===0&&adopt.passed===188);
 ck("full Root200 report subject exact",j("adopted_peers/Root200_review.json").source.sha256===H.sha256(bank[Object.keys(bank).find(x=>x.endsWith("MiddleRemaining"))].text));
 ck("full Cap807 report subject exact",j("adopted_peers/Cap807_review.json").subject.sha256===H.sha256(bank[Object.keys(bank).find(x=>x.endsWith("SixteenPhaseFortyFour"))].text));
 ck("both parent peer reports remain native pending",files["adopted_peers/Root200_review.json"].includes("UNCOMPILED")&&files["adopted_peers/Cap807_review.json"].includes("UNCOMPILED"));
 const rows=j("validation/scalar_sanity.json").scalarRows;
 ck("scalar sanity only the two stated profiles",rows.length===4&&rows.every(x=>(x.s===4&&x.p===1&&x.b===10&&x.l===7)||(x.s===5&&x.p===0&&x.b===11&&x.l===8)));
 ck("all actual full terminal equations retained",["thirteenPhase44Tail A44=S++[16]","Q 46=(18::11::6::B)++[14]","sevenPhase48Residual (3::17::U) 14=(8::11::t::T)++[4]"].every(x=>s.includes(x)));
 ck("no A44 nonempty assumption",!s.includes("A44≠[]"));
 ck("both raw parents retained",D.result(s,"eleven_one_middle_thirteen_following_sources").startsWith("(ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧"));
 return {schema:"p196-middle-thirteen-static-author-checks/v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,scope:"Source-byte, complete-contract, typed-projection and preservation checks only. No Lean/compiler/kernel execution."};
}
