function reviewTenThird(data,H){
 const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(id,ok,evidence){checks.push({id,pass:!!ok,evidence});if(!ok)throw Object.assign(Error("Current comparison failed: "+id),{retained_checks:checks});}
 const pins={
 source:"00dc6bf3ee9813d8c7aed98b93cd0b4c77024c13",
 audit:"3f77db70b96ca3754c7a1424587b13fbb8f53765",
 second:"fc20b488b86888710de64495a1ca178635cf5071",
 temporal:"083cf7fba8822d348de14ba69f424e868053a459",
 foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",
 admission:"799407553cfdd1537794c95e9f08d61874b2dc49",
 handoff:"b320ebf1acfce839fa5f98652d60193aead3d5de",
 types:"754d499e649f389d84a183925b9f94e06a8bf484"};
 for(const [key,pin]of Object.entries(pins))check("whole-input:"+key,H.fingerprint(data[key]).git_blob_sha1===pin,pin);
 const T=JSON.parse(data.types),D=JSON.parse(data.handoff),A=JSON.parse(data.admission);
 check("source-admitted-parent",A.source.git_blob_sha1===pins.second&&A.status==="ROOT_ADMITTED_STRICT_COMPILE_DEFAULT_KERNEL_REPLAY_COMPLETE_LITERAL_AUDIT",A.status);
 check("type-source-binding",T.source.git_blob_sha1===pins.source&&T.audit.git_blob_sha1===pins.audit,[T.source,T.audit]);
 check("reader-whole-pin",H.fingerprint(T.reader.text).git_blob_sha1===T.reader.pin.git_blob_sha1,T.reader.pin);
 check("annotation-whole-pin",H.fingerprint(T.nat_annotation_utility.text).git_blob_sha1===T.nat_annotation_utility.pin.git_blob_sha1,T.nat_annotation_utility.pin);
 check("renderer-whole-pin",H.fingerprint(T.renderer.text).git_blob_sha1===T.renderer.pin.git_blob_sha1,T.renderer.pin);
 const R=new Function(T.reader.text+";return makeTypeReader();")();
 const nat=new Function(T.nat_annotation_utility.text+";return nat;")();
 const defs=Object.fromEntries(Object.entries(T.definitions).map(([k,v])=>[k,{params:v.params,ast:v.ast}]));
 const norm=R.normalizer(defs),strip=s=>R.strip(s).replace(/\s+/g,"");
 function wholeType(d){let a=nat(d.resultAst);for(let i=d.groups.length-1;i>=0;i--)a=["bind","∀",d.groups[i].name,nat(d.groups[i].ast),a];return norm(a);}
 const names=["same_three_consecutive_ten_return_source","same_four_consecutive_ten_return_source","same_actual196_outer_ten_temporal_third_descent"];
 const expected=[4,5,5],sourceDecls={},auditDecls={};
 for(let i=0;i<names.length;i++){
  const n=names[i],s=R.declaration(data.source,n),a=R.declaration(data.audit,n+"_literal");sourceDecls[n]=s;auditDecls[n]=a;
  check("complete-arity:"+n,s.groups.length===expected[i]&&a.groups.length===expected[i],{source:s.groups.length,literal:a.groups.length});
  check("complete-alpha-type:"+n,eq(wholeType(s),wholeType(a)),"All public inputs and conclusion, all Prop aliases expanded.");
  check("literal-application:"+n,strip(a.body)==="byexactP196.Research.Actual196OuterTenReturnThirdColumns."+n+s.groups.map(g=>g.name).join(""),a.body);
 }
 const publicNames=[...data.source.matchAll(/^theorem ([A-Za-z_][A-Za-z0-9_]*)/gm)].map(m=>m[1]);
 check("exact-public-inventory",eq(publicNames,names),publicNames);
 check("exact-literal-inventory",eq([...data.audit.matchAll(/^theorem ([A-Za-z_][A-Za-z0-9_]*)/gm)].map(m=>m[1]),names.map(n=>n+"_literal")),names);
 for(const [key,ns,suffix]of [["source","P196.Research.Actual196OuterTenReturnThirdColumns",""],["audit","P196.Research.Actual196OuterTenReturnThirdColumnsLiteralAudit","_literal"]]){
  const expectedQueries=names.flatMap(n=>["#check "+ns+"."+n+suffix,"#print axioms "+ns+"."+n+suffix]);
  check("ordered-six-queries:"+key,eq(data[key].split("\n").filter(l=>/^#(?:check|print axioms) /.test(l)),expectedQueries),expectedQueries);
  check("no-admission-bypass:"+key,!/\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(R.strip(data[key]).replace(/^#print axioms.*$/gm,"")),"No proof placeholders, custom axioms or native decision mechanism.");
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 2048","maxHeartbeats 4000000"])check("option:"+key+":"+option,data[key].includes("set_option "+option),option);
 }
 check("sole-admitted-source-import",eq(data.source.split("\n").filter(l=>l.startsWith("import ")),["import Actual196OuterTenReturnSecondColumnsCore"]),"Accepted parent only.");
 check("sole-audit-import",eq(data.audit.split("\n").filter(l=>l.startsWith("import ")),["import Actual196OuterTenReturnThirdColumnsCore"]),"Current new source only.");
 const copied=["seed_canonical","actual_admissible","actual_second_room","actual_reflected_second","actual_growing_second","actual_flat_second"];
 for(const n of copied){const x=R.declaration(data.source,n),y=R.declaration(data.second,n);check("exact-copy-header:"+n,x.header===y.header,H.fingerprint(x.header));check("exact-copy-body:"+n,x.body===y.body,H.fingerprint(x.body));}
 const defSources={Canonical:"foundation",ActualHead:"temporal",ActualGrowth:"temporal",OuterTenEntry:"temporal",FourStepTenReturn:"temporal",TenSecondTransition:"second",TenReturnSecondData:"second",ThirdSourceSupport:"source",StableThirdSourceSupport:"source",ThreeReturnThirdData:"source",FourReturnThirdData:"source",TenReturnThirdData:"source"};
 for(const [name,key]of Object.entries(defSources)){
  const d=R.defFrom(data[key],name),held=T.definitions[name];
  check("complete-definition:"+name,eq(held.params,d.params)&&eq(held.ast,nat(d.ast))&&held.raw_definition===d.raw.header+":="+d.raw.body,{source:pins[key],parameter_count:d.params.length});
 }
 const sd=R.defFrom(data.source,"ThreeReturnThirdData");
 const parentTwo=R.declaration(data.second,"same_two_consecutive_ten_return_source");
 check("whole-two-return-parent",sd.ast[0]==="op"&&sd.ast[1]==="∧"&&eq(norm(sd.ast[2]),norm(parentTwo.resultAst)),"Exact full parent conclusion is first conjunct.");
 const four=R.defFrom(data.source,"FourReturnThirdData");
 check("whole-three-return-parent",strip(four.raw.body).startsWith("ThreeReturnThirdDatas∧"),four.raw.body);
 const parentT=R.declaration(data.second,"same_actual196_outer_ten_temporal_second_descent");
 const childT=sourceDecls[names[2]];
 check("original-five-input-telescope",eq(parentT.groups.map(g=>({name:g.name,ast:nat(g.ast)})),childT.groups.map(g=>({name:g.name,ast:nat(g.ast)}))),parentT.groups.map(g=>g.name));
 check("whole-original-history-and-steps",strip(childT.result.replace("TenReturnThirdData","TenReturnSecondData"))===strip(parentT.result),"Only the final selected-data predicate is strengthened.");
 const oldData=R.defFrom(data.second,"TenReturnSecondData").raw.body,newData=R.defFrom(data.source,"TenReturnThirdData").raw.body;
 const cut=newData.indexOf("∧\n    (∀ j,j+2<count");
 check("same-selected-data-original-prefix",cut>0&&strip(newData.slice(0,cut))===strip(oldData),"All original selected r/count/time/entry/heads/edges/width/first-visit/transition fields.");
 check("same-r-count-new-intervals",newData.includes("(∀ j,j+2<count → ThreeReturnThirdData (r+4*j))")&&newData.includes("(∀ j,j+3<count → FourReturnThirdData (r+4*j))"),"Same r+4*j; three and four original edge windows.");
 check("same-parent-consumption-once",(childT.body.match(/same_actual196_outer_ten_temporal_second_descent/g)||[]).length===1,"One actual temporal parent call.");
 check("same-parent-reassembly",strip(childT.body).includes("refine⟨width,columns,history,steps,r,count,time,entry,heads,edges,entryWidth,first,transitions,sources,?_,?_⟩"),"Every original field reused verbatim.");
 for(const offset of [4,8,12])check("exact-return-offset:"+offset,data.source.includes("FourStepTenReturn ((r+4*j)+"+offset+")"),offset);
 const expectedSets=[{second:4,thirds:[5,6,7,8,9,14,15,16,17,18]},{second:5,thirds:[4,7,8,9,13,16,17,18]},{second:13,thirds:[5,6,7,8,14,15,16,17,18]},{second:14,thirds:[4,7,8,13,16,17,18]}];
 for(let i=0;i<4;i++)check("retained-support-list:"+expectedSets[i].second,eq(D.experiment.source_support[i],expectedSets[i]),expectedSets[i]);
 check("retained-34-count",D.experiment.source_support.reduce((n,r)=>n+r.thirds.length,0)===34,34);
 const removed=["5,4","5,13","14,4","14,13"];
 check("retained-four-transient-pairs",eq(D.experiment.graph.iterated_dead_end_removal.at(-1),removed),removed);
 check("retained-30-count",D.experiment.graph.cycle_reachable_candidates.length===30,30);
 check("retained-cycle-not-actual-history",D.experiment.graph.out["4,6"].includes("4,6"),"Recorded scalar self-edge only; source states no finite count bound.");
 check("experiment-not-reexecuted",D.experiment.cells===1216&&D.experiment.compatible===1216&&D.experiment.continued===441&&D.draft_source_saved===false,{cells:D.experiment.cells,compatible:D.experiment.compatible,continued:D.experiment.continued,method:"Read original saved metadata only; no table or graph computation."});
 for(const x of [4,5,13,14]){
  const start=data.source.indexOf("private theorem source_"+x+"_closed :"),end=data.source.indexOf("\n\n",start);
  const block=data.source.slice(start,end);
  check("closed-kernel-certificate:"+x,start>=0&&block.includes("∀ y : Fin 19, ∀ e f g h : Fin 2")&&block.includes("ThirdSourceSupport "+x+" y.val")&&block.includes("unfold ThirdSourceSupport thirdProjection\n  decide"),"Ordinary kernel decide source, not executed by this checker.");
 }
 check("physical-flat-third-retains-low-carry",data.source.includes("let r2 := (p2+p1/10)%10+(p2+f)%10"),"Unlike a generic simplified scalar row, the actual low carry remains.");
 check("small-p1-bridge",data.source.includes("private theorem projected_first_second_small")&&data.source.includes("(x+1)%10+(10+(x+(y+e)/10)/10)%10≤9"),"Source support internally implies low carry zero when comparing with the retained experiment.");
 const proof=data.source.slice(data.source.indexOf("private theorem same_actual_ten_return_third_projection"),data.source.indexOf("def ThreeReturnThirdData"));
 for(const row of ["pOne","pTwo","rOne","rTwo","qOne","qTwo","uOne","uTwo"])check("linked-actual-row:"+row,new RegExp("have "+row+" : ActualColumns").test(proof)&&proof.includes("pOne pTwo rOne rTwo qOne qTwo uOne uTwo"),row);
 const actualBits=[
 "let e := carry (ActualColumns s) (ActualWidth s-1-2)",
 "let f := carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-2)",
 "let g := carry (ActualColumns (s+2)) (ActualWidth (s+2)-1-2)",
 "let h := carry (ActualColumns (s+3)) (ActualWidth (s+3)-1-2)"];
 for(let i=0;i<actualBits.length;i++)check("actual-reflected-bit:"+i,proof.includes(actualBits[i]),actualBits[i]);
 check("room-derived-from-actual-time",data.source.includes("change t+4*3≤4*ActualWidth t+4 at bound")&&data.source.includes("have positive : 0<s := actual_ten_time_positive s sHead"),"No public room premise.");
 check("actual-seed-time-excluded",data.source.includes("change (7 : Nat)=10 at head"),"ActualHead zero is7, so a head10 return has positive time.");
 check("source-third-bound-derived",sourceDecls[names[0]].body.includes("(actual_admissible s).2.2.1 2")&&sourceDecls[names[0]].body.includes("actual_third_room s"),"Finite19 proof input comes from original admissibility.");
 check("three-return-neighbor-window",sourceDecls[names[0]].body.includes("same_two_consecutive_ten_return_source (s+4) second shiftedThird"),"Same outgoing state is the next two-return source.");
 check("four-return-next-triple",sourceDecls[names[1]].body.includes("(s+4) second shiftedThird shiftedFourth"),"Same outgoing state has a complete next three-return proof.");
 check("no-public-carry-or-room-premises",sourceDecls[names[0]].groups.length===4&&sourceDecls[names[1]].groups.length===5&&childT.groups.length===5,"Exact interfaces already compared in full.");
 check("no-return-count-bound",!/[\s(]count[ ]*[≤<][ ]*\d/.test(R.strip(data.source)),"No unconditional upper bound on actual return count.");
 return {schema:"p196-outer-ten-third-current-author-comparisons-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",comparison_count:checks.length,checks,source:pins.source,audit:pins.audit,old_experiment_reexecuted:false,native_executed:false,provider_execution:0,scope:"Current author byte/type/API/physical-link comparisons only; not genuine peer or Lean acceptance."};
}
