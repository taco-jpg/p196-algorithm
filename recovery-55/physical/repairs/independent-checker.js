return function(H,T,INPUTraw){
 "use strict";
 const I=JSON.parse(INPUTraw),R={},pins={},checks=[],encode=v=>JSON.stringify(v,null,2)+"\n";
 const stable=v=>JSON.stringify(v);
 function need(name,v){checks.push({name,pass:v===true});if(v!==true)throw Error("Independent review refusal: "+name);}
 function eq(name,a,b){need(name,stable(a)===stable(b));}
 need("Exact review schema",I.schema==="p196.common03.two-source-independent-input.v1");
 need("Exactly26 complete roles",I.records.length===26);
 for(const r of I.records){
  need("Unique complete role "+r.role,!Object.hasOwn(R,r.role)&&typeof r.complete_utf8==="string");
  pins[r.role]=H.pin(r.complete_utf8);eq("Whole input "+r.role,pins[r.role],r.identity);R[r.role]=r.complete_utf8;
 }
 const A=JSON.parse(R["author-input"]),S=JSON.parse(R["author-source"]),P=JSON.parse(R.proposal),Q=JSON.parse(R.pairs),F=JSON.parse(R.interfaces);
 need("Pinned submitted SOURCE",pins["author-source"].git_blob==="161845520a457d3d2fe23f0a879404bce198f811");
 need("Pinned submitted checker",pins["author-checker"].git_blob==="411735b11dde7d92123c2b9523c76ce2eabad7a3");
 need("Pinned exact author replay",pins["author-replay"].git_blob==="ecf806a28ec9c1205736237507f8d252d3614aab");
 eq("Exact author22 role domain",Object.keys(A.inputs).sort(),Object.keys(R).filter(k=>!k.startsWith("author-")).sort());
 for(const [role,p]of Object.entries(A.inputs))eq("Author role binding "+role,pins[role],p);
 eq("SOURCE input locator",S.INPUT,pins["author-input"]);eq("SOURCE checker body",S.checker_utf8,R["author-checker"]);
 eq("SOURCE complete pairs",S.complete_pairs,Q);eq("SOURCE complete interfaces",S.complete_interface_preservation,F);
 eq("SOURCE complete proposal",S.complete_physical_proposal,P);eq("SOURCE result pin",S.result,pins["author-replay"]);
 const replay=JSON.parse(R["author-replay"]);
 need("Exact255 author conditions",replay.check_count===255&&replay.checks.length===255&&replay.checks.every(c=>c.pass===true));
 const paths=["lean/P196/DigitCarry/Centres/CompanionRuns/Overflow.lean","lean/P196/Periodic/UniformFamilies/RegularNoReturn/Schema.lean"],names=["other_companion_odd","row_canonical"],stems=["overflow","schema"];
 eq("Exactly two M paths",P.operations.map(x=>[x.op,x.path]),paths.map(p=>["M",p]));
 need("Exactly two complete pairs",Q.pairs.length===2);
 function mask(s){
  let out="",i=0,depth=0,line=false,string=false;
  while(i<s.length){
   const c=s[i],p=s.slice(i,i+2);
   if(line){out+=c==="\n"?"\n":" ";if(c==="\n")line=false;i++;continue;}
   if(depth){if(p==="/-"){out+="  ";depth++;i+=2;}else if(p==="-/"){out+="  ";depth--;i+=2;}else{out+=c==="\n"?"\n":" ";i++;}continue;}
   if(string){if(c==="\\"){out+="  ";i+=2;continue;}out+=c==="\n"?"\n":" ";if(c==='"')string=false;i++;continue;}
   if(p==="--"){out+="  ";line=true;i+=2;continue;}if(p==="/-"){out+="  ";depth=1;i+=2;continue;}
   if(c==='"'){out+=" ";string=true;i++;continue;}out+=c;i++;
  }
  if(depth||string)throw Error("Unclosed lexical region");return out;
 }
 function declarations(s){
  const m=mask(s),starts=[...m.matchAll(/^(?:(?:private|protected|noncomputable|unsafe)\s+)*(theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([^\s(:]+)/gm)];
  return starts.map((x,i)=>{
   const end=i+1<starts.length?starts[i+1].index:s.length;let h=-1;
   if(x[1]==="structure"){const w=m.slice(x.index,end).search(/\bwhere\b/);if(w<0)throw Error("Missing where");h=x.index+w+5;}
   else{let a=0,b=0,c=0;for(let j=x.index;j<end;j++){const z=m[j];if(z==="(")a++;if(z===")")a--;if(z==="[")b++;if(z==="]")b--;if(z==="{")c++;if(z==="}")c--;if(a===0&&b===0&&c===0&&m.slice(j,j+2)===":="){h=j+2;break;}}}
   if(h<0)throw Error("Missing assignment "+x[2]);return{kind:x[1],name:x[2],start:x.index,end,headerEnd:h,header:s.slice(x.index,h),whole:s.slice(x.index,end)};
  });
 }
 const interfaces=[],spans=[],controls=s=>s.split("\n").filter(l=>/^\s*(?:import |namespace |end(?: |$)|open |set_option |#)/.test(l));
 for(let i=0;i<2;i++){
  const before=R[stems[i]+"-before"],after=R[stems[i]+"-after"],q=Q.pairs[i],op=P.operations[i];
  eq("Whole before image "+i,q.before_utf8,before);eq("Whole after image "+i,q.after_utf8,after);
  eq("Before identity "+i,q.before,H.pin(before));eq("After identity "+i,q.after,H.pin(after));
  eq("Before Git tuple "+i,op.before,{mode:"100644",type:"blob",git_blob:H.pin(before).git_blob,bytes:H.pin(before).bytes});
  eq("After Git tuple "+i,op.after,{mode:"100644",type:"blob",git_blob:H.pin(after).git_blob,bytes:H.pin(after).bytes});
  need("One declared span "+i,q.edits.length===1);const e=q.edits[0];
  need("Finite source offset "+i,Number.isSafeInteger(e.offset_utf16)&&e.offset_utf16>=0&&e.offset_utf16<=before.length);
  need("Exact UTF8 offset "+i,H.utf8(before.slice(0,e.offset_utf16)).length===e.offset_utf8);
  need("Exact old span "+i,before.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);
  need("Exact new span "+i,after.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);
  need("Whole forward "+i,before.slice(0,e.offset_utf16)+e.after+before.slice(e.offset_utf16+e.before.length)===after);
  need("Whole inverse "+i,after.slice(0,e.offset_utf16)+e.before+after.slice(e.offset_utf16+e.after.length)===before);
  if(i===0){
   const h="theorem other_companion_odd (s x : Nat) (hs : s≤17) (hs0 : 1≤s) (hn : s≠9)\n    (he : s%2=0) (hx : Companion (base s) x) (hxs : x≠s) : x%2=1 := by\n";
   need("Complete unique public hn header",before.split(h).length===2&&after.split(h).length===2);
   need("Exactly15-byte anonymous existing hypothesis use",e.before===""&&e.after==="  have _ := hn\n"&&H.pin(after).bytes-H.pin(before).bytes===15);
   need("Immediate proof-local insertion",e.offset_utf16===before.indexOf(h)+h.length);
   need("Literal remaining proof",after.includes(h+"  have _ := hn\n  unfold Companion base kap at hx\n  split at hx <;> omega"));
  }else{
   need("One explicit identifier replacement",e.before==="Option.or_some"&&e.after==="Option.some_or"&&before.split(e.before).length===2&&after===before.replace(e.before,e.after));
   need("Same4899-byte length",H.pin(before).bytes===4899&&H.pin(after).bytes===4899);
   need("Literal branch/only-list/goal proof context",before.includes("| some d => simpa only [hh,Option.or_some] using hlast")&&after.includes("| some d => simpa only [hh,Option.some_or] using hlast"));
   need("Different or_some-prime not selected",!after.includes("Option.or_some'"));
  }
  eq("All source controls literal "+i,controls(before),controls(after));
  const a=declarations(before),b=declarations(after);need("Exact written declaration domain "+i,a.length===(i?22:9)&&b.length===a.length);
  const rows=[];
  for(let j=0;j<a.length;j++){
   const x=a[j],y=b[j];eq("Declaration name/kind "+i+"/"+j,[x.kind,x.name],[y.kind,y.name]);
   eq("Complete written public header "+i+"/"+j,x.header,y.header);
   if(x.name!==names[i])eq("Whole unrelated declaration "+i+"/"+j,x.whole,y.whole);
   if(["def","abbrev","structure","class","inductive"].includes(x.kind))eq("Whole definition/structure "+i+"/"+j,x.whole,y.whole);
   if(x.name===names[i])need("Only selected proof body "+i,e.offset_utf16>=x.headerEnd&&e.offset_utf16+e.before.length<=x.end);
   rows.push({kind:x.kind,name:x.name,complete_written_header:x.header,header_identity:H.pin(x.header),whole_before:H.pin(x.whole),whole_after:H.pin(y.whole),whole_literal:x.whole===y.whole});
  }
  interfaces.push({path:paths[i],declarations:rows});spans.push({path:paths[i],before:H.pin(before),after:H.pin(after),...e,forward:true,inverse:true});
 }
 need("All31 complete written headers",interfaces.reduce((n,r)=>n+r.declarations.length,0)===31);
 need("Exactly two changed declaration bodies",interfaces.flatMap(x=>x.declarations).filter(x=>!x.whole_literal).length===2);
 const official=R["official-option"],oc=JSON.parse(R["official-commit"]),provider=JSON.parse(R["official-option-provider"]),common=": (some a).or o = some a := rfl";
 need("Pinned official4.19 full commit",oc.sha==="6caaee842e9495688c1567e78c0e68dbb96942aa");
 need("Exact official source provider",provider.sha===H.pin(official).git_blob&&provider.content===official&&provider.display_url==="https://github.com/leanprover/lean4/blob/6caaee842e9495688c1567e78c0e68dbb96942aa/src/Init/Data/Option/Lemmas.lean");
 need("Official current complete proposition/proof",official.split("@[simp] theorem some_or "+common).length===2);
 need("Official deprecated identical proposition/proof",official.split('@[deprecated some_or (since := "2024-11-03")] theorem or_some '+common).length===2);
 const stdout=R["original-stdout"],lines=stdout.split("\n"),errors=lines.flatMap((s,i)=>{const m=/^error: (.+\.lean):(\d+):(\d+): (.*)$/.exec(s);return m?[{stdout_line:i+1,path:m[1],line:Number(m[2]),column:Number(m[3]),message:m[4]}]:[];});
 eq("Two exact whole-stream source diagnostics",errors,[
 {stdout_line:1110,path:"././././P196/DigitCarry/Centres/CompanionRuns/Overflow.lean",line:53,column:65,message:"unused variable \u0060hn\u0060"},
 {stdout_line:2167,path:"././././P196/Periodic/UniformFamilies/RegularNoReturn/Schema.lean",line:115,column:31,message:"\u0060Option.or_some\u0060 has been deprecated: use \u0060Option.some_or\u0060 instead"}]);
 need("Two failed Lean process exits retained",lines.filter(s=>s==="error: Lean exited with code 1").length===2);
 need("All four error-prefix records accounted",lines.filter(s=>s.startsWith("error: ")).length===4);
 const footer=stdout.split("Some required builds logged failures:\n");
 need("Complete failed module footer",footer.length===2&&footer[1]==="- P196.DigitCarry.Centres.CompanionRuns.Overflow\n- P196.Periodic.UniformFamilies.RegularNoReturn.Schema\n");
 need("Overflow old diagnostic line",R["overflow-before"].split("\n")[52].includes("(hn : s≠9)"));
 need("Schema old diagnostic line",R["schema-before"].split("\n")[114].includes("Option.or_some"));
 eq("Whole original stdout identity",P.original_failure.stdout,H.pin(stdout));
 need("Original failed run/job/source scope",P.original_failure.run===53081734950&&P.original_failure.job===164404648677&&P.original_failure.partition===3&&P.original_failure.source_snapshot==="1f8c71a9dc558e31c39bc87ef56e046a7029ca4c"&&P.original_failure.source_lean_tree==="c837557561adbfd09e1a961f32c78151c87203af");
 const commit=JSON.parse(R["current-commit"]),beforeTrees={},afterTrees={},inverseTrees={},required=new Set([""]);
 need("Actual07f commit/root",commit.sha==="07f80453869d3ddc8a6612655add77908eef20e5"&&commit.tree.sha==="ad46eb0a4fa763e519b7459809f9d994fd10b7b4");
 eq("Exact actual sole parent",commit.parents.map(p=>p.sha),["20cc819f4095a5560bb20a7647693d1532cf82b4"]);
 need("Fresh ordinary commit/root reads",I.fresh_read_observations.length===2&&I.fresh_read_observations.every(x=>x.whole_raw_literal_to_role===true&&stable(x.identity)===stable(H.pin(R[x.record_role]))));
 for(const path of paths){let p=path.slice(0,path.lastIndexOf("/"));while(p){required.add(p);p=p.includes("/")?p.slice(0,p.lastIndexOf("/")):"";}}
 eq("Complete exact ancestor domain",Object.keys(R).filter(k=>k.startsWith("tree:")).map(k=>k.slice(5)).sort(),[...required].sort());
 for(const d of required){const o=JSON.parse(R["tree:"+d]);need("Whole native provider "+d,o.truncated===false&&Array.isArray(o.tree));need("Native before hash "+d,T(H,o.tree).sha===o.sha);beforeTrees[d]=o;}
 need("Fresh root matches commit",beforeTrees[""].sha===commit.tree.sha);
 need("Current Lean matches failed original",beforeTrees.lean.sha===P.original_failure.source_lean_tree);
 for(const d of required){if(!d)continue;const p=d.includes("/")?d.slice(0,d.lastIndexOf("/")):"",name=d.slice(d.lastIndexOf("/")+1),e=beforeTrees[p].tree.find(x=>x.path===name);need("Exact ancestor edge "+d,e&&e.mode==="040000"&&e.type==="tree"&&e.sha===beforeTrees[d].sha);}
 const order=[...required].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length),plain=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(Object.hasOwn(e,"size")?{size:e.size}:{})});
 let literal=0;
 for(const d of order){
  const entries=beforeTrees[d].tree.map(e=>{const full=d?d+"/"+e.path:e.path,op=P.operations.find(x=>x.path===full);if(op){eq("Exact actual source leaf "+full,{mode:e.mode,type:e.type,git_blob:e.sha,bytes:e.size},op.before);return{...e,sha:op.after.git_blob,size:op.after.bytes};}if(afterTrees[full])return{...e,sha:afterTrees[full].sha};literal++;return e;});
  afterTrees[d]={sha:T(H,entries).sha,tree:entries};need("Independent projected native hash "+d,afterTrees[d].sha===P.computed_after_directories[d].sha);
  eq("Independent complete after entries "+d,entries.map(plain),P.computed_after_directories[d].entries.map(plain));
 }
 for(const d of order){const entries=afterTrees[d].tree.map(e=>{const full=d?d+"/"+e.path:e.path,op=P.operations.find(x=>x.path===full);return op?{...e,sha:op.before.git_blob,size:op.before.bytes}:inverseTrees[full]?{...e,sha:inverseTrees[full]}:e;});inverseTrees[d]=T(H,entries).sha;need("Whole native inverse "+d,inverseTrees[d]===beforeTrees[d].sha);}
 need("All84 unaffected immediate entries literal",literal===84);
 need("Exact projected root",afterTrees[""].sha==="4786488432d04cc2d9b09577772a367b4ee2fea9");
 need("Exact projected Lean",afterTrees.lean.sha==="5fa6e4f639ddea7b55ff360eb034c0b1af605d3f");
 need("No file count change",P.base.declared_files===121874&&P.target.declared_files===121874);
 need("No source policy/interface weakening",["compiler_or_linter_policy_changes","source_import_or_registry_changes","public_declaration_header_changes","ordinary_definition_or_structure_changes"].every(k=>P[k]===0));
 need("No original endpoint or product admission",I.original_endpoints_requested===0&&P.original_Actions_requests===0&&P.cache_or_product_selected===false&&P.partial_common03_product_selected===false);
 return encode({schema:"p196.common03.two-source-independent-result.v1",status:"PASS_SOURCE_AND_CURRENT_BEFORE_TREE_ONLY",input:H.pin(INPUTraw),author_SOURCE:pins["author-source"],author_replay:pins["author-replay"],author_conditions:255,conditions:checks.length,checks,whole_pairs:spans,interfaces,original_diagnostics:errors,official_Lean:{commit:oc.sha,source:H.pin(official),path:provider.display_url,identical_explicit_statement_and_proof:common},actual_before:{commit:commit.sha,root:commit.tree.sha,Lean:beforeTrees.lean.sha,declared_files:121874},independently_projected_after:{commit:null,root:afterTrees[""].sha,Lean:afterTrees.lean.sha,declared_files:121874},changed_directories:required.size,other_immediate_entries_literal:literal,whole_inverse:inverseTrees[""],no_submitted_defect_found:true,compiler_execution:false,official_replay:false,current_native_acceptance:null,product_reuse_admission:null,partial_common03_product_selected:false,original_endpoint_requests:0,ref_writes:0,qualification:"Exact written interface/proof-splice/current-before-tree and projected-after-tree correspondence only. Kernel-inferred type/axiom acceptance and all changed-module/dependent-object identities require separately selected fresh verification. Original printed axioms or Lake Replayed labels are not current official replay."});
};