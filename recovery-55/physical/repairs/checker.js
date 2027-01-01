return (function review(H,T,raw){
 const expected={"current-commit":{"bytes":1459,"sha256":"210a7d27bd12132a24caf8c7f18c5dcdba53e4631445171a2188b6b5d15b49ff","git_blob":"a7f17da0076fd66aa3d1e5fc946fa3733e9bd32d"},"overflow-before":{"bytes":5460,"sha256":"f4d67a7ad48a6b35e4140a40c1c82003bdba455321c4db808a7ec74f0a6d3133","git_blob":"f463e0ac0d3d432dd2d8e99b09ec850aaa649e0d"},"overflow-after":{"bytes":5475,"sha256":"3687545516c3537ef9ba4a8fc80ac76be518e901e16591e36268d3f1682f89d1","git_blob":"502da8ce407a4f69aa06945845cca902eb38f0a7"},"schema-before":{"bytes":4899,"sha256":"b817cda10961012b91565b8091843a20130e04627f15dd3a2638ed320f5e16f9","git_blob":"88a11b9b649a1ec351ceb9d176519ae5161361a6"},"schema-after":{"bytes":4899,"sha256":"c6f11852513bec45974a442c85b7379b00a2ed7eb0e9432ed44c640e2bb8a6f9","git_blob":"6c4e5ce87ec56ed46fec14d720cd5e4d1ebddde5"},"official-option":{"bytes":28695,"sha256":"7e7a9193cd5086c24cf12eb487bf2bbae5cc1f626fa1960d7531ccd97012d208","git_blob":"983b63e58cefa71347db5abcd9158f3f72bebf75"},"official-commit":{"bytes":61867,"sha256":"08fe2e5836e879e7f0a5e7f2f0744b7c7993b88df7c97b293899e8e1cf3fe89e","git_blob":"fa85917c8a4609bb06d2d22bebf4381829cc7bf3"},"official-option-provider":{"bytes":29740,"sha256":"ce68340c7ad3f328f7e0016fe42d904360dde5afb3e2d185ed1f3e3b8a68cc21","git_blob":"e6bd5a11cb8541ed83fabfa6c3bb7f4b6d158004"},"independent-option-review":{"bytes":2810,"sha256":"a5460ee36af88ea14f7cd21b216dd766853a251236f685decca8cf9f2c43c38f","git_blob":"7b38e44a5fe55a85eaa82be92e0d6c3a172658b9"},"original-stdout":{"bytes":315247,"sha256":"caaddd071ded18f9c5ca646b0a71a686dff299218d59c82c1141fc6abc6bf6f0","git_blob":"904bfb3482df72f6180f325b8ab0dcdecc7de363"},"pairs":{"bytes":22894,"sha256":"d9354e733d39ee714ddba1a406a53df5064875569b0bb982dc41de1e718d84c5","git_blob":"8b457d4993963daeb6589b00b6b1b3563769ed7d"},"interfaces":{"bytes":33202,"sha256":"6803d0ba0897500d1aec767c822c8d603c9e93d96ea9f86d29f4124c1e688e2e","git_blob":"a2faa2ff880f0b5e0716bec4b244f82f7104a069"},"proposal":{"bytes":37906,"sha256":"517d68ca2bf635d64da5e39d259994206d782dd52926d6bf22d5757dd1f2f4d4","git_blob":"023676b9d6e5175b77352974c9c8b48c3168e706"},"tree:":{"bytes":2981,"sha256":"a37bb1330ec57e45ea4da39bce12f03f69c682060dbc20061659a1328850fa38","git_blob":"92ec4f05b3404a1dc8773e331c1aa07fc757c93e"},"tree:lean":{"bytes":1747,"sha256":"2a9e5f4bf30e3123ad9f02504db6e2d42902bc151571f98df20c1bc7af413101","git_blob":"5d75784eaf08777d03e4e84b373453187245840f"},"tree:lean/P196":{"bytes":2735,"sha256":"ca36d0af8adf6b01d8b84350512442a0469d7e4ef651f19b3001b39a4ade716c","git_blob":"cd23b33962058fb3818f7c1dbe446cfc92aa4a3b"},"tree:lean/P196/DigitCarry":{"bytes":5566,"sha256":"fbe75489975661761965737a84b73b1a661a3ed5e26637179771318fbb0d5132","git_blob":"409fd9178f6341e1e80df840d4de8c49a34b2518"},"tree:lean/P196/DigitCarry/Centres":{"bytes":1922,"sha256":"2f842588f24a1e5663bde8749333821c668951e07bb036a9a57039fb96094923","git_blob":"9d03b4110135da30b025ec58aaa04796d6ae3eba"},"tree:lean/P196/DigitCarry/Centres/CompanionRuns":{"bytes":2008,"sha256":"dab18fac6e79c531b8ab57a4150f9db6d4aaa4729b134e872e038358f1fbcd09","git_blob":"d2ef31edd988951eb3862b26b9c9461c4e3f17d4"},"tree:lean/P196/Periodic":{"bytes":2758,"sha256":"d826dc31a4134f051b6b9a2a386f9993b5a0a0dcde96ce70d4c53ac81cc3e1cd","git_blob":"7b0d809bf6f64c066842eaf79fa84cc4dd3eaf46"},"tree:lean/P196/Periodic/UniformFamilies":{"bytes":623,"sha256":"cba88b85108b97ae22bbc8a59edd856d1217aa56f1d201ff9ed5c3fb2faee324","git_blob":"41f709fb6c73d2e31e2a3517aea62480e1b900b5"},"tree:lean/P196/Periodic/UniformFamilies/RegularNoReturn":{"bytes":1766,"sha256":"b72d977e2055e1c8fd648998c4d7c689f5f6355f36a3e56a30bfae994b246849","git_blob":"ac39f356227b4490fcf6ad48e3299d1c450675fe"}},decl=function declarations(raw){
 const starts=[...raw.matchAll(/^(?:theorem|def|structure|abbrev|class|inductive|instance)\s+([^\s(:]+)[^\n]*/gm)];
 return starts.map((m,i)=>{
  const end=i+1<starts.length?starts[i+1].index:raw.length;
  const block=raw.slice(m.index,end);
  const kind=m[0].split(/\s/)[0];
  const assign=block.indexOf(":=");
  const header=kind==="structure"?block.split("\n")[0]+"\n":block.slice(0,assign+2);
  return {name:m[1],kind,start:m.index,end,header,body:block.slice(header.length),whole:block};
 });
},checks=[];
 const stable=x=>JSON.stringify((function f(v){if(Array.isArray(v))return v.map(f);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,f(v[k])]));return v;})(x));
 function test(name,ok){checks.push({name,pass:ok===true});if(ok!==true)throw Error("REFUSAL: "+name);}
 function eq(n,a,b){test(n,stable(a)===stable(b));}
 eq("Complete exact input domain",Object.keys(raw).sort(),Object.keys(expected).sort());
 for(const [role,pin] of Object.entries(expected))eq("Whole input "+role,H.pin(raw[role]),pin);
 const p=JSON.parse(raw.proposal),pairs=JSON.parse(raw.pairs),ifs=JSON.parse(raw.interfaces),commit=JSON.parse(raw["current-commit"]);
 test("Current base commit/root",commit.sha==="07f80453869d3ddc8a6612655add77908eef20e5"&&commit.tree.sha==="ad46eb0a4fa763e519b7459809f9d994fd10b7b4");
 test("Source-only target",p.status==="DETACHED_SOURCE_ONLY_NO_COMMIT_OR_REF_ACTION"&&p.target.commit===null&&p.target.tree_hosted===false&&p.native_compilation_or_replay_performed===false&&p.Root_adoption===null&&p.current_native_acceptance===null);
 eq("Exact two-M counts",p.counts,{A:0,M:2,D:0,R:0,changed_directories:9,other_immediate_directory_entries_literal:84});
 test("No product/admission/endpoint selection",p.original_Actions_requests===0&&p.cache_or_product_selected===false&&p.partial_common03_product_selected===false);
 for(const key of ["compiler_or_linter_policy_changes","source_import_or_registry_changes","public_declaration_header_changes","ordinary_definition_or_structure_changes"])test("Zero "+key,p[key]===0);
 eq("Pairs correspondence",p.whole_pairs,H.pin(raw.pairs));eq("Interface correspondence",p.interface_preservation,H.pin(raw.interfaces));
 const paths=["lean/P196/DigitCarry/Centres/CompanionRuns/Overflow.lean","lean/P196/Periodic/UniformFamilies/RegularNoReturn/Schema.lean"];
 eq("Exact two paths",p.operations.map(x=>x.path),paths);test("Two whole pairs",pairs.pairs.length===2);
 const summaries=[];
 for(let i=0;i<2;i++){
  const stem=i?"schema":"overflow",before=raw[stem+"-before"],after=raw[stem+"-after"],pair=pairs.pairs[i],op=p.operations[i];
  test("Typed M "+i,op.op==="M");
  eq("Whole before tuple "+i,op.before,{mode:"100644",type:"blob",git_blob:H.pin(before).git_blob,bytes:H.pin(before).bytes});
  eq("Whole after tuple "+i,op.after,{mode:"100644",type:"blob",git_blob:H.pin(after).git_blob,bytes:H.pin(after).bytes});
  eq("Whole before body "+i,pair.before_utf8,before);eq("Whole after body "+i,pair.after_utf8,after);
  eq("Whole before pin "+i,pair.before,H.pin(before));eq("Whole after pin "+i,pair.after,H.pin(after));
  test("One exact span "+i,pair.edits.length===1);const e=pair.edits[0];
  test("Finite exact byte/code-unit offsets "+i,Number.isSafeInteger(e.offset_utf16)&&e.offset_utf16>=0&&Number.isSafeInteger(e.offset_utf8)&&H.pin(before.slice(0,e.offset_utf16)).bytes===e.offset_utf8);
  test("Exact preimage span "+i,before.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);
  test("Whole forward "+i,before.slice(0,e.offset_utf16)+e.after+before.slice(e.offset_utf16+e.before.length)===after);
  test("Exact afterimage span "+i,after.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);
  test("Whole inverse "+i,after.slice(0,e.offset_utf16)+e.before+after.slice(e.offset_utf16+e.after.length)===before);
  if(i===0){
   eq("Only anonymous use inserted",[e.before,e.after],["","  have _ := hn\n"]);
   test("Named public binder retained",before.includes("(hs0 : 1≤s) (hn : s≠9)")&&after.includes("(hs0 : 1≤s) (hn : s≠9)"));
   test("Exact proof-local context",after.includes("(he : s%2=0) (hx : Companion (base s) x) (hxs : x≠s) : x%2=1 := by\n  have _ := hn\n  unfold Companion base kap at hx\n  split at hx <;> omega"));
   test("Exactly15 added bytes",H.pin(after).bytes===H.pin(before).bytes+15);
  }else{
   eq("Only explicit theorem-name substitution",[e.before,e.after],["Option.or_some","Option.some_or"]);
   test("Same complete4899-byte length",H.pin(before).bytes===4899&&H.pin(after).bytes===4899);
   test("Exact simp-only context",after.includes("| some d => simpa only [hh,Option.some_or] using hlast"));
  }
  const a=decl(before),b=decl(after),record=ifs.interfaces[i];
  test("Exact declaration domain "+i,a.length===b.length&&a.length===(i?22:9));
  const controls=s=>s.split("\n").filter(x=>/^(import |namespace |end |open |set_option |#)/.test(x));
  eq("All imports/namespaces/options/queries literal "+i,controls(before),controls(after));
  eq("Recorded controls "+i,record.imports_namespaces_options_and_queries,controls(before));
  const rows=a.map((x,j)=>{
   const y=b[j];eq("Declaration name/kind "+i+"/"+j,[x.name,x.kind],[y.name,y.kind]);eq("Complete exported header "+i+"/"+j,x.header,y.header);
   if(["def","structure"].includes(x.kind))eq("Whole definition/structure "+i+"/"+j,x.whole,y.whole);
   if(!((i===0&&x.name==="other_companion_odd")||(i===1&&x.name==="row_canonical")))eq("Other whole declaration "+i+"/"+j,x.whole,y.whole);
   return {name:x.name,kind:x.kind,header_utf8:x.header,header_identity:H.pin(x.header),complete_declaration_before:H.pin(x.whole),complete_declaration_after:H.pin(y.whole),entire_declaration_literal:x.whole===y.whole,definition_or_structure_literal:["def","structure"].includes(x.kind)?x.whole===y.whole:null};
  });
  eq("Complete interface record "+i,record.declarations,rows);
  summaries.push({path:paths[i],declarations:rows.length,changed_proof_declarations:rows.filter(x=>!x.entire_declaration_literal).map(x=>x.name),all_exported_headers_literal:true,all_definitions_and_structures_literal:true});
 }
 test("All31 public headers",ifs.total_declarations===31&&summaries.reduce((n,r)=>n+r.declarations,0)===31);
 const official=raw["official-option"],up=JSON.parse(raw["official-commit"]),provider=JSON.parse(raw["official-option-provider"]),peer=JSON.parse(raw["independent-option-review"]);
 test("Pinned official Lean4.19 full commit",up.sha==="6caaee842e9495688c1567e78c0e68dbb96942aa");
 test("Official whole source path/provider",provider.sha===H.pin(official).git_blob&&provider.content===official&&provider.display_url==="https://github.com/leanprover/lean4/blob/6caaee842e9495688c1567e78c0e68dbb96942aa/src/Init/Data/Option/Lemmas.lean");
 test("Exact current theorem proposition/proof",official.split("@[simp] theorem some_or : (some a).or o = some a := rfl").length===2);
 test("Exact deprecated proposition/proof/successor",official.split('@[deprecated some_or (since := "2024-11-03")] theorem or_some : (some a).or o = some a := rfl').length===2);
 test("No distinct or_some prime substitution",!raw["schema-after"].includes("Option.or_some'"));
 test("Independent source-only result",peer.status==="PASS_SOURCE_ONLY");eq("Peer whole before",peer.before,H.pin(raw["schema-before"]));eq("Peer whole after",peer.after,H.pin(raw["schema-after"]));
 const errors=raw["original-stdout"].split("\n").flatMap((s,i)=>{const m=/^error: (.+\.lean):(\d+):(\d+): (.*)$/.exec(s);return m?[{stdout_line:i+1,path:m[1],line:Number(m[2]),column:Number(m[3]),message:m[4]}]:[];});
 test("Exactly two original source errors",errors.length===2);
 test("Exact hn error",errors[0].path.endsWith(paths[0].slice(5))&&errors[0].line===53&&errors[0].column===65&&errors[0].message==="unused variable `hn`");
 test("Exact deprecated-name error",errors[1].path.endsWith(paths[1].slice(5))&&errors[1].line===115&&errors[1].column===31&&errors[1].message==="`Option.or_some` has been deprecated: use `Option.some_or` instead");
 eq("Original stdout pin",p.original_failure.stdout,H.pin(raw["original-stdout"]));
 const dirs=p.literal_boundaries.map(x=>x.path),bt={},at={},inverse={};
 test("Nine complete directory paths",dirs.length===9&&new Set(dirs).size===9);
 for(const d of dirs){
  const row=p.literal_boundaries.find(x=>x.path===d),obj=JSON.parse(raw["tree:"+d]);
  eq("Whole directory provider "+d,H.pin(raw["tree:"+d]),row.provider);
  test("Complete actual native before "+d,obj.sha===row.sha&&obj.truncated!==true&&T(H,obj.tree).sha===obj.sha);bt[d]=obj;
 }
 test("Base complete Lean tree",bt[""].tree.find(x=>x.path==="lean").sha===bt.lean.sha&&bt.lean.sha==="c837557561adbfd09e1a961f32c78151c87203af");
 const order=[...dirs].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length);let literal=0;
 const tuples=es=>es.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(Object.hasOwn(e,"size")?{size:e.size}:{})}));
 for(const d of order){
  const entries=bt[d].tree.map(e=>{
   const path=d?d+"/"+e.path:e.path,op=p.operations.find(x=>x.path===path);
   if(op){eq("Exact existing leaf "+path,{mode:e.mode,type:e.type,git_blob:e.sha,bytes:e.size},op.before);return {...e,sha:op.after.git_blob,size:op.after.bytes};}
   if(at[path]){test("Exact old directory boundary "+path,e.mode==="040000"&&e.type==="tree"&&e.sha===bt[path].sha);return {...e,sha:at[path].sha};}
   literal++;return e;
  });
  at[d]={sha:T(H,entries).sha,entries};test("Computed native after "+d,at[d].sha===p.computed_after_directories[d].sha);
  eq("Complete after tuples "+d,tuples(entries),tuples(p.computed_after_directories[d].entries));
 }
 test("84 other immediate entries literal",literal===84);
 for(const d of order){
  const entries=at[d].entries.map(e=>{const path=d?d+"/"+e.path:e.path,op=p.operations.find(x=>x.path===path);return op?{...e,sha:op.before.git_blob,size:op.before.bytes}:inverse[path]?{...e,sha:inverse[path]}:e;});
  inverse[d]=T(H,entries).sha;test("Complete native inverse "+d,inverse[d]===bt[d].sha);
 }
 eq("Whole inverse map",inverse,p.inverse);
 test("Exact computed root/Lean",at[""].sha===p.target.computed_tree&&at.lean.sha===p.target.computed_lean_tree&&at[""].sha==="4786488432d04cc2d9b09577772a367b4ee2fea9"&&at.lean.sha==="5fa6e4f639ddea7b55ff360eb034c0b1af605d3f");
 return {schema:"P196_COMMON03_TWO_M_SOURCE_REPLAY_RESULT_V1",status:"PASS_SOURCE_AND_COMPUTED_TREE_ONLY",checks,check_count:checks.length,inputs:expected,operations:p.operations,base:p.base,target:p.target,original_diagnostics:errors,interface_preservation:summaries,official_rewrite_proposition:"(some a).or o = some a",official_rewrite_proofs:"rfl",independent_review:expected["independent-option-review"],changed_directories:9,other_immediate_entries_literal:84,whole_inverse:inverse[""],native_execution:false,prior_product_reuse_admitted:false,partial_common03_product_selected:false,original_Actions_requests:0,ref_writes:0,qualification:"Exact source/interface/native-tree correspondence only. Actual compilation, official same-object replay and all existing native/axiom gates remain mandatory. No actual commit or cache admission is supplied."};
});
