"use strict";
function inversePrefix(word) {
  let ng=[{source:[],low:0,high:0}];
  for (const v of word) {
    const next=[];
    for (const s of ng) for(let a=0;a<19;a++) for(let z=0;z<2;z++)
      if(Math.floor((a+z)/10)===s.high && (a+s.low)%10+(a+z)%10===v)
        next.push({source:s.source.concat(a),low:Math.floor((a+s.low)/10),high:z});
    ng=next;
  }
  const nonGrowing=ng.filter(s=>s.source.length>0&&s.source[0]>0).map(s=>s.source);
  let growing=[];
  if(word.length&&word[0]>0&&word[0]<=10) {
    const first=word[0]<=9?word[0]+9:9;
    let gs=[{source:[first],low:Math.floor(first/10),high:1,previous:first}];
    for(const v of word.slice(1)) {
      const next=[];
      for(const s of gs) for(let a=0;a<19;a++) for(let z=0;z<2;z++)
        if(Math.floor((s.previous+z)/10)===s.high &&
           (a+s.low)%10+(s.previous+z)%10===v)
          next.push({source:s.source.concat(a),low:Math.floor((a+s.low)/10),high:z,previous:a});
      gs=next;
    }
    growing=gs.filter(s=>[0,1].some(z=>Math.floor((s.previous+z)/10)===s.high)).map(s=>s.source);
  }
  return {nongrowing:nonGrowing,growing,all:nonGrowing.concat(growing)};
}
function review(input,root106,knownParentReviewText,H){
 const records=[],test=(name,ok,detail)=>records.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const norm=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(norm):Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const pin=(text,want,name)=>test(name,eq(H(text),want),H(text));
 const src=input.source,audit=input.audit,api=input.api,deps=input.dependencies;
 pin(src,api.source,"candidate_source_whole");pin(audit,api.audit,"candidate_audit_whole");
 test("uncompiled_status",api.status==="SOURCE_ONLY_UNCOMPILED"&&input.native_invocations===0);
 test("no_holes_or_unjustified_axioms",!/\b(sorry|admit|native_decide)\b/.test(src)&&!/(^|\n)\s*(axiom|unsafe|constant)\b/.test(src));
 test("explicit_elaboration_settings",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false"));
 test("two_exact_public_endpoints",api.endpoints.length===2&&(src.match(/^theorem /gm)||[]).length===2);
 const callers=[["k","W","c","e","digits","hW","hc","he","can","word"],["k","W","c","t","e","digits","hW","hc","ht","he","can","word"]];
 for(let k=0;k<2;k++){
   const ep=api.endpoints[k],expanded=api.expanded_audits[k],short=ep.local_name;
   pin(ep.raw_type,ep.raw_type_pin,"full_type:"+short);
   test("source_type:"+short,src.includes("theorem "+short+ep.raw_type+" := by"));
   test("all_callers:"+short,eq(ep.arguments,callers[k]));
   test("named_audit:"+short,audit.includes("example"+ep.raw_type+" :=\n  "+short+" "+ep.arguments.join(" ")));
   pin(expanded.raw_type,expanded.pin,"expanded_type:"+short);
   test("expanded_audit:"+short,audit.includes("example"+expanded.raw_type+" :=\n  "+short+" "+ep.arguments.join(" ")));
   test("axiom_audit:"+short,audit.includes("#print axioms "+ep.name));
 }
 for(const d of api.definitions){
   pin(d.text,d.pin,"predicate_pin:"+d.name);
   test("whole_predicate:"+d.name,src.includes(d.text+"\n")&&audit.includes(d.text.split(" : Prop :=\n")[1]+" := Iff.rfl"));
 }
 for(const [k,s]of Object.entries(input.suppliers))pin(s.body,s.pin,"whole_supplier:"+k);
 const boundary=input.suppliers.Boundary;
 for(const [name,x]of [["OneFourEarlier",api.accepted_boundary_structure],["OneFourSourceCases",api.accepted_boundary_cases]]){
   pin(x.text,x.pin,"accepted_predicate_pin:"+name);test("accepted_predicate_body:"+name,boundary.body.includes(x.text));
 }
 const supplierTexts=[...Object.values(input.suppliers).map(x=>x.body),input.pending_parent.source];
 for(const h of input.complete_imported_interfaces){
   pin(h.header,h.header_pin,"complete_header:"+h.name);
   test("literal_original_header:"+h.name,supplierTexts.some(s=>s.includes(h.header+" :=")));
 }
 const id=x=>({module:x.module,imports:x.imports,source:{bytes:x.source.bytes,sha256:x.source.sha256,blob:x.source.git_blob||x.source.blob},object:{bytes:x.object.bytes,sha256:x.object.sha256,blob:x.object.git_blob||x.object.blob}});
 const hist=JSON.parse(input.historical_dependency_text),oldMap=new Map(hist.accepted_provider_closure.map(x=>[x.module,x])),current=new Map(root106.providers.map(x=>[x.module,x]));
 const origin=deps.accepted_metadata_origin;
 pin(input.historical_dependency_text,{bytes:origin.bytes,sha256:origin.sha256,git_blob:origin.git_blob},"historical_accepted_metadata_whole");
 const rows=deps.accepted_providers;
 const bad=rows.filter(r=>!oldMap.has(r.module)||!eq(id(r),id(oldMap.get(r.module)))).map(r=>r.module);
 test("all119_existing_accepted_identities",rows.length===119&&!bad.length,{count:rows.length,mismatches:bad});
 const common=rows.filter(r=>current.has(r.module)),conflicts=common.filter(r=>!eq(id(r),id(current.get(r.module)))).map(r=>r.module);
 test("all106_current_pairs_retained",common.length===106&&!conflicts.length,{common:common.length,conflicts});
 const bResult=JSON.parse(input.boundary_original_result),bRow=rows.find(r=>r.module===boundary.module);
 test("accepted_boundary_original_gate",bResult.status==="PASSED"&&bResult.same_object_unchanged&&bResult.input_files_unchanged);
 const bp=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.blob});
 test("accepted_boundary_source_object",eq(bp(bResult.target.source),bp(bRow.source))&&eq(bp(bResult.object),bp(bRow.object))&&eq(H(boundary.body),bp(bRow.source)));
 test("accepted_boundary_permitted_axioms",Object.values(bResult.build_axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)))&&Object.values(bResult.imported_axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
 const pending=deps.pending_providers;
 test("onlyM265_pending",pending.length===1&&pending[0].module===input.pending_parent.api.module&&pending[0].object===null&&pending[0].status==="SOURCE_ONLY_UNCOMPILED");
 pin(input.pending_parent.source,pending[0].source,"unchanged_M265_source");
 pin(input.pending_parent.audit,pending[0].audit,"unchanged_M265_audit");
 test("genuine_M265_report_literal",input.pending_parent.genuine_text===knownParentReviewText&&input.pending_parent.genuine.checks.failed===0&&input.pending_parent.genuine.native_status==="NOT_RUN");
 const reconstruction=input.parent_reconstruction;
 test("M265_parent_retained_literally",reconstruction.extended_definition.slice(0,-reconstruction.appended.length).replace("def FourStepSelectedHistory","def ThreeNongrowingHistory")===reconstruction.parent_definition&&input.pending_parent.source.includes(reconstruction.parent_definition));
 const all=new Map([...rows,...pending].map(x=>[x.module,x])),seen=new Set(),active=new Set(),holes=[],cycles=[];
 function visit(n){if(!n.startsWith("P196."))return;if(active.has(n)){cycles.push(n);return;}if(seen.has(n))return;const r=all.get(n);if(!r){holes.push(n);return;}active.add(n);r.imports.forEach(visit);active.delete(n);seen.add(n);}
 const direct=[...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);direct.forEach(visit);
 test("exact120_node_import_graph",eq(direct,deps.direct_imports)&&seen.size===120&&!holes.length&&!cycles.length,{reachable:seen.size,holes,cycles});
 const fourth=[],fifth=[],width=[];
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let f=0;f<2;f++)for(let x=0;x<19;x++)
 if(Math.floor((9+9*a+b)/10)===a&&Math.floor((x+f)/10)===b&&17+c===(x+a)%10+(9+9*a+b)%10)
 fourth.push({a,b,c,f,x,lo4:Math.floor((x+a)/10),conditions:x===8+c+9*b&&Math.floor((x+a)/10)===b&&b<=a&&(c!==1||b===a)&&(!(a===0&&c===1)||f===0)});
 for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let e=0;e<2;e++)for(let f=0;f<2;f++)for(let n=0;n<2;n++)for(let x=0;x<19;x++)
 if(Math.floor((x+n)/10)===f&&10+2*c+e===(x+b)%10+(8+c+9*b+f)%10)
 fifth.push({b,c,e,f,n,x,lo5:Math.floor((x+b)/10),conditions:x===2+c+e+9*f&&Math.floor((x+b)/10)===f});
 for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let e=0;e<2;e++)for(let f=0;f<2;f++)width.push({b,c,e,f,left:8+c+9*b,right:2+c+e+9*f,equal:8+c+9*b===2+c+e+9*f});
 test("all_fourth_scalar_cells",eq(fourth,input.fourth_scalar_cells)&&fourth.length===9&&fourth.every(x=>x.conditions));
 test("all_fifth_scalar_cells",eq(fifth,input.fifth_scalar_cells)&&fifth.length===28&&fifth.every(x=>x.conditions));
 test("all_width8_reflections",eq(width,input.width_eight_observations)&&width.length===16&&width.every(x=>!x.equal));
 const inverse=[];
 for(const row of input.finite_cases){
   const got=inversePrefix(row.current),remaining=got.all.filter(w=>(w[1]===3&&w[2]===9)||(w[1]===12&&w[2]===18));
   const generated=[];for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let f=0;f<2;f++)if(b<=a&&(row.c!==1||b===a)&&(!(a===0&&row.c===1)||f===0))generated.push([10,3+9*a,9+9*a,8+row.c+9*b,2+row.c+row.e+9*f]);
   test("independent_original_inverse:"+row.c+","+row.e,eq(got.all,row.all)&&eq(remaining,row.remaining)&&eq(generated,remaining)&&got.nongrowing.length===0);
   inverse.push({c:row.c,e:row.e,current:row.current,original:got,accepted_boundary_filtered:remaining,formula:generated});
 }
 test("all_four_current_parameters",input.finite_cases.length===4&&new Set(input.finite_cases.map(x=>x.c+","+x.e)).size===4);
 test("fourths17_and18_preserved",inverse.some(x=>x.formula.some(w=>w[3]===17))&&inverse.some(x=>x.formula.some(w=>w[3]===18)));
 test("SAME_boundary_parent_retained",src.includes("OneFourEarlier k W 0 K digits p")&&src.includes("prefix5,ble,cb,cf,lowVector,highVector")&&src.includes("hn,\n    prefix5"));
 test("SAME_last_M265_witness",src.includes("(k-1-1-1) J c e r (by omega) cbit ebit rCan rWord")&&src.includes("one,two,three,sameK,sameL,sameJ,oldAge,selected,currentRoom,age"));
 test("physical_ports_use_original_equations",["folded_carry_transition","folded_delay_update","folded_emission_overflow","parent.columns","parent.mode"].every(s=>src.includes(s)));
 test("no_boundary_reproof",!src.includes("theorem actual_one_four_twelve_thirteen_growing"));
 const failed=records.filter(x=>!x.pass);
 return {schema:"P196_M266_DISTINCT_ROOT_SOURCE_REVIEW_V1",status:failed.length?"SOURCE_REVIEW_BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",reviewer:"Root95",source_author:"M193",source_commit:"a222bbbafbb1ef4e3be28c2ceca4c51c16f51046",source:H(src),audit:H(audit),source_unchanged:true,full_source_read:true,complete_endpoints:api.endpoints,complete_predicates:api.definitions,accepted_structure:api.accepted_boundary_structure,accepted_cases:api.accepted_boundary_cases,parent_reconstruction:reconstruction,checks:{passed:records.length-failed.length,failed:failed.length,records},independent_scalar:{fourth,fifth,width8:width},independent_prefix_inversion:inverse,mathematical_observations:["The accepted actual boundary chooses the SAME predecessor once, retaining the complete OneFourEarlier structure including current/earlier canonical rows, mode, width step, full map and original source cases.","Its two original source families yield a=0/1 with the actual first three columns and both carry directions. The original second reverse carry, fourth growing emission and next reverse carry force the selected fourth and correlated b/f restrictions.","The original fifth growing emission and next reverse carry force the selected fifth and the exact lower fifth carry. The complete low/high carry vectors refer to the SAME physical source.","At source width8, symmetry identifies columns3/4, but their two affine formulas cannot agree for allowed b/c/e/f. Thus source width>=9 and current width>=10. The actual earlier row supplies age>=2.","The second endpoint retains the entire664-byte M265 parent and adds the new history only on its existing r/J at clock k-3, yielding W>=10 and k>=5. No original arm is removed.","The eighteen remaining five-prefix words are conditional local possibilities after the accepted boundary restriction. They establish neither actual occurrence nor complete-word realizability. Fourth17/18 alternatives remain explicit."],source_blockers:failed.map(x=>x.name),native_status:"NOT_RUN",native_invocations:0,accepted_provider_builds:0,accepted_provider_replays:0,p196_status:"UNRESOLVED"};
}
module.exports={review,inversePrefix};
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),{H}=require("./evidence_utils.cjs");
 const r=review(JSON.parse(fs.readFileSync(process.argv[2],"utf8")),JSON.parse(fs.readFileSync(process.argv[3],"utf8")),fs.readFileSync(process.argv[4],"utf8"),H);
 process.stdout.write(JSON.stringify(r,null,2)+"\n");process.exitCode=r.checks.failed?1:0;
}
