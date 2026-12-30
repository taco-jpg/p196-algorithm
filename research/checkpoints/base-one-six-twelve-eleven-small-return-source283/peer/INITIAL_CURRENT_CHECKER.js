function reviewCurrent283(I,R,H){
 const rows=[],add=(name,pass,detail)=>rows.push({id:rows.length+1,name,pass:!!pass,...(detail?{detail}:{})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),N=x=>R.normalizer({})(x);
 const src=I.records["source/OneEightLow111BaseOneSixTwelveElevenSmallReturnCore.lean.txt"].body,audit=I.records["source/OneEightLow111BaseOneSixTwelveElevenSmallReturnCoreLiteralAudit.lean.txt"].body;
 const parent=I.records["accepted272/SOURCE.lean.txt"].body,pa=I.records["accepted272/FULL_LITERAL_AUDIT.lean.txt"].body;
 const types=JSON.parse(I.records["CURRENT_TYPE_INPUTS.json"].body),desc=JSON.parse(I.descriptor.body),carrier=JSON.parse(I.carrier.body);
 const s=R.declaration(src,"same_selected_six_twelve_eleven_small_return"),a=R.declaration(audit,"same_selected_six_twelve_eleven_small_return_literal"),p=R.declaration(parent,"same_selected_base_one_six_twelve_thirteen_next_ports");
 const pn=[...pa.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]),pl=R.declaration(pa,pn[0]);
 const common=JSON.parse(I.commonMap.body).definitions,defs={};
 for(const name of ["Matched","Admissible","LowerMismatch","LowerFourMatchedExit","BaseOneElevenNineContinuation","BaseOneMatchedOneNextPorts","BaseOneFifteenNextPorts"])defs[name]=common[name];
 defs.SixTwelveThirteenNextPorts=R.defFrom(parent,"SixTwelveThirteenNextPorts");
 defs.SixTwelveElevenSmallReturn=R.defFrom(src,"SixTwelveElevenSmallReturn");
 const X=x=>R.normalizer(defs)(x);
 function shape(d){return N(d.params.reduceRight((b,n)=>["bind","∀",n,null,b],d.ast));}
 for(const [path,r] of Object.entries(I.records))add("whole required origin "+path,eq(H.fingerprint(r.body),r.pin)&&r.whole_readback);
 add("all21 mathematically required origins",Object.keys(I.records).length===21);
 add("candidate source/audit descriptor pins",eq(desc.source,H.fingerprint(src))&&eq(desc.full_audit,H.fingerprint(audit)));
 const cf=carrier.files;
 for(const entry of JSON.parse(I.index.body).entries.filter(e=>e.role==="CURRENT_AUTHOR_BODY")){
  const x=Array.isArray(cf)?cf.find(f=>f.path===entry.path):cf[entry.path],text=x?.text??x?.body;
  add("complete current carrier member "+entry.path,typeof text==="string"&&text===I.records[entry.path].body&&eq(H.fingerprint(text),entry.pin));
 }
 add("full original22 and literal22 arities",s.groups.length===22&&a.groups.length===22);
 for(let i=0;i<22;i++){
  add("complete current input literal "+i,eq(X(s.groups[i].ast),N(a.groups[i].ast)));
  add("unchanged parent source input "+i,eq(N(s.groups[i].ast),N(p.groups[i].ast)));
  add("unchanged parent literal input "+i,eq(N(a.groups[i].ast),N(pl.groups[i].ast)));
 }
 add("complete current full result",eq(X(s.resultAst),N(a.resultAst)));
 add("entire source272 result retained",s.resultAst[0]==="op"&&s.resultAst[1]==="∧"&&eq(N(s.resultAst[2]),N(p.resultAst)));
 add("entire accepted272 full literal retained",a.resultAst[0]==="op"&&a.resultAst[1]==="∧"&&eq(N(a.resultAst[2]),N(pl.resultAst)));
 add("literal application exact original22 order",a.body.replace(/\s+/g," ").trim()==="by exact same_selected_six_twelve_eleven_small_return P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall atExit");
 for(const name of Object.keys(defs))add("current exact definition template "+name,types.definitions[name]&&eq(shape(types.definitions[name]),shape(defs[name])));
 const phase=I.records["phase/SOURCE.lean.txt"].body;
 add("actual phase LowerMismatch definition",eq(shape(R.defFrom(phase,"LowerMismatch")),shape(defs.LowerMismatch)));
 add("actual unused UpperMismatch definition",eq(shape(R.defFrom(phase,"UpperMismatch")),shape(types.definitions.UpperMismatch)));
 add("actual Foundation Admissible definition",eq(shape(R.defFrom(I.foundation.body,"Admissible")),shape(defs.Admissible)));
 add("10 template entries9 reached one unused",Object.keys(types.definitions).length===10&&Object.keys(defs).length===9);
 const copies=JSON.parse(I.records["CURRENT_EXACT_COPIES.json"].body);
 for(const c of copies.copies){const origin=Object.values(I.records).find(r=>r.pin.git_blob_sha1===c.origin_source);add("exact zero-credit copy "+c.name,!!origin&&src.includes(c.raw_text)&&origin.body.includes(c.raw_text)&&eq(H.fingerprint(c.raw_text),c.whole_declaration_pin)&&c.new_credit===0);}
 add("all nine helpers zero credit",copies.total===9&&copies.copies.length===9);
 const commands=b=>b.split("\n").filter(x=>x.trimStart().startsWith("#"));
 add("source query inventory",eq(commands(src),["#check same_selected_six_twelve_eleven_small_return","#print axioms same_selected_six_twelve_eleven_small_return"]));
 add("audit query inventory",eq(commands(audit),["#check same_selected_six_twelve_eleven_small_return_literal","#print axioms same_selected_six_twelve_eleven_small_return_literal"]));
 add("sole public theorem and one added definition",(src.match(/^theorem /gm)||[]).length===1&&(src.match(/^def /gm)||[]).length===1);
 add("one complete audit theorem",(audit.match(/^theorem /gm)||[]).length===1);
 add("exact three admitted imports",eq([...src.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]),["OneEightLow111BaseOneSixTwelveThirteenNextPortsCore","HeadTenTransientReflectedCarries","OneEightLow111GlobalSmallFourImmediateExitCore"]));
 add("audit sole current module import",eq([...audit.matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]),["OneEightLow111BaseOneSixTwelveElevenSmallReturnCore"]));
 add("original source safety options retained",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false")&&src.includes("set_option maxHeartbeats 8000000"));
 add("no bypass proof terms",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(R.strip(src)+"\n"+R.strip(audit)));
 add("no public broad omega",!/\bomega\b/.test(s.body));
 const headten=I.records["acceptedHeadTen/SOURCE.lean.txt"].body,core256=I.records["accepted256Core/SOURCE.lean.txt"].body;
 const lower=R.declaration(headten,"same_head_ten_lower_reflected_one"),adj=R.declaration(core256,"same_growing_future_no_adjacent_eighteen"),step=R.declaration(phase,"same_matched_ancestor_phase_step");
 add("actual HeadTen supplier13",lower.groups.length===13);
 add("actual Core256 supplier9",adj.groups.length===9);
 add("actual phase supplier11",step.groups.length===11);
 for(const [skey,akey]of [["accepted272/SOURCE.lean.txt","accepted272/ROOT_COMPONENT_ADMISSION.json"],["accepted277/COPY_REFERENCE.lean.txt","accepted277/ROOT_COMPONENT_ADMISSION.json"],["accepted256Core/SOURCE.lean.txt","accepted256Core/ROOT_COMPONENT_ADMISSION.json"]]){
  const rec=JSON.parse(I.records[akey].body),sp=I.records[skey].pin;
  add("actual accepted source join "+skey,rec.status.startsWith("ADMITTED")&&rec.source.git_blob_sha1===sp.git_blob_sha1&&rec.source.sha256===sp.sha256);
 }
 const htA=JSON.parse(I.records["acceptedHeadTen/ROOT_COMPONENT_ADMISSION.json"].body);
 add("HeadTen full admission retained",I.records["acceptedHeadTen/ROOT_COMPONENT_ADMISSION.json"].pin.git_blob_sha1==="4563518cf46a65120576a05a03315e7960a10ccb"&&JSON.stringify(htA).includes("00ca1b40ccd21f4dea21788051cce2846d9bb1dd"));
 add("parent applied once to same22 arguments",(s.body.match(/have parent := same_selected_base_one_six_twelve_thirteen_next_ports/g)||[]).length===1&&s.body.includes("P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0\n    hcU hcT hcR hcQ hcB hcC hsmall atExit"));
 add("new guards remain conclusions",s.body.includes("refine ⟨parent,?_⟩\n  intro pOne qEleven uNineEarlier qFifteen uSix qTwelve qNextEleven"));
 add("Q aliases normalized before use",s.body.includes("change Q n=12 at qTwelve")&&s.body.includes("change Q j=11 at qNextEleven"));
 add("same parent branch selected",s.body.includes("parent.2 pOne qEleven uNineEarlier qFifteen uSix (Or.inl qTwelve)"));
 add("internal nonhead room for intermediate matches",s.body.includes("middleRoom k 4 kRoom (Or.inl rfl) matchedK")&&s.body.includes("middleRoom l 5 lRoom (Or.inr rfl) matchedL")&&s.body.includes("middleRoom m 4 mRoom (Or.inl rfl) matchedM"));
 add("accepted lower supplier at actual same index",s.body.includes("same_head_ten_lower_reflected_one P U W L (i+1)")&&s.body.includes("same_head_ten_lower_reflected_one P U W L l"));
 add("physical adjacent Q18 contradiction at l,m",s.body.includes("same_growing_future_no_adjacent_eighteen Q L l\n      hQ mL hcQ hcB hcC hsmall qEighteenL")&&s.body.includes("qEighteenM"));
 add("both final nonhead room alternatives retained",s.body.includes("(lower_not_head (P l) lowerL.1)")&&s.body.includes("(zero_matched_not_head (P l) (carry P (W-l)) matchedZero.1)"));
 add("both strict returns retain original U n",s.body.includes("small_return_decrease (U l) (U n) (Or.inl uThree) uSix")&&s.body.includes("small_return_decrease (U l) (U n) (Or.inr uFour) uSix"));
 const scalar=[];
 for(let u=3;u<=15;u++)for(let aa=0;aa<2;aa++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){
  const t=(u+1)%10+(u+aa)%10,r=t%10+(t+b)%10;
  const premise=Math.floor((u+aa)/10)===0&&Math.floor((t+b)/10)===0&&Math.floor((r+c)/10)===1;
  const conclusion=(u===3&&t===7+aa&&r===14+2*aa+b)||((u===4||u===9)&&t===9&&r===18&&aa===0&&b===0);
  scalar.push({u,a:aa,b,c,t,r,premise,conclusion,pass:!premise||conclusion});
 }
 add("independent current low100/high001 scalar104 cells",scalar.length===104&&scalar.every(x=>x.pass));
 const suffix=[];
 for(let b=0;b<2;b++)for(let c=0;c<2;c++){const r=16+b,q=(r+1)%10+(r+c)%10;suffix.push({b,c,r,q,pass:q===13+2*b+c&&Math.floor((r+1)/10)===1});}
 add("independent Lower3 final formula4 cells",suffix.length===4&&suffix.every(x=>x.pass));
 const failed=rows.filter(x=>!x.pass);
 return{schema:"p196-source283-independent-current-review-evidence-v1",status:failed.length?"CURRENT_FINDING":"PASS_CURRENT_COMPARISONS",counts:{comparisons:rows.length,passed:rows.length-failed.length,failed:failed.length},rows,independent_new_scalar_data:{current_helper_cells:104,applicable:scalar.filter(x=>x.premise).length,final_lower_cells:4,rows:scalar,final_lower_rows:suffix,qualification:"Necessary local arithmetic verification only; not trajectories or actual196 ancestry."},input_count:22,full_input_count:22,definition_names:Object.keys(defs),old_or_author_suite_rerun:0,native_or_provider_execution:0};
}
