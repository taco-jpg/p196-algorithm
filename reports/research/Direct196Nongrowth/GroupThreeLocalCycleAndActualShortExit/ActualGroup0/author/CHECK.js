function run(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact,prop,spine,project};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[],ck=(n,p,d)=>{checks.push({name:n,pass:!!p,detail:d??null});if(!p)throw Error(n);},same=(n,a,b)=>ck(n,a===b);
const pd=P.decl(I.bodies.parent,"actual196_older_third_four_nongrowing_history"),pa=P.decl(I.bodies.parent_audit,"example"),td=P.decl(I.bodies.current_tenth,"physical_zero_departure_current_tenth"),ta=P.decl(I.bodies.current_tenth_audit,"example");
const ps=P.prop(pd.result),pas=P.prop(pa.result);
const widths={m:"N",k:"K",j:"J",c:"C",b:"B",f:"U",a:"V",e:"W",d:"L"};
const inst=td.result.replace(/\b[mkjcbfaed]\b/g,x=>"(columnSum "+x+" "+widths[x]+")");
const ext=" ∧\n                  (wordPrefix (columnSum m N) 6 = [10,11,8,5,6,6] →\n                    columnSum f U 5 = 6 → columnSum m N 6 = 0 → columnSum m N 7 = 0 →\n                    ("+inst+"))";
function leaf(s){ck("last SAME-X delimiter "+s.length,s.endsWith("L = T+5)"));return s.slice(0,-1)+ext+")";}
const sl=leaf(ps.right.raw),al=leaf(pas.right.raw),sr="("+pd.result+") ∧\n    ("+sl+")",ar="("+pa.result+") ∧\n    ("+al+")";
const imports=["P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory","P196.Direct196Nongrowth.OlderThirdZeroDepartureCurrentTenth"],opens=I.bodies.parent.split("\n").filter(x=>x.startsWith("open ")),opts=I.bodies.parent.split("\n").filter(x=>x.startsWith("set_option "));
opens.push("open P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory");
const ctx=opens.join("\n")+"\n"+opts.join("\n"),fq=I.module+"."+I.endpoint;
const source=imports.map(x=>"import "+x).join("\n")+"\n\n/-!\nSOURCE_ONLY_UNCOMPILED. The whole original24 parent and SAME witnesses remain.\nOnly the retained group0 zero-zero leaf receives full74, including full71.\nThe F exit is not a selected-Q exit. No new caller premise is introduced.\n-/\nnamespace "+I.module+"\n"+ctx+"\n\n"+I.construction.copied.map(c=>c.body).join("\n")+"\n"+I.construction.table_helpers+"\ntheorem "+I.endpoint+"\n    "+pd.domain+" :\n    "+sr+" := "+I.construction.proof+"\n#print axioms "+I.endpoint+"\n\nend "+I.module+"\n";
const audit="import "+I.module+"\n"+ctx+"\nopen "+I.module+"\n\n#check @"+fq+"\n#print "+fq+"\n#print axioms "+fq+"\n\nexample\n    "+pa.domain+" :\n    "+ar+" := by\n  exact "+fq+" "+pd.names.join(" ")+"\n";
const ds=P.decl(source,I.endpoint),da=P.decl(audit,"example");
same("original domain source/audit",pd.domain,pa.domain);same("whole24 domain source",ds.domain,pd.domain);same("whole24 domain audit",da.domain,pa.domain);
ck("whole24 arity",ds.names.length===24&&da.names.length===24);
same("full74 result source/audit",td.result,ta.result);ck("full74 arity",td.names.length===74);
same("whole parent retained",P.prop(ds.result).left.raw,ps.raw);same("whole expanded parent retained",P.prop(da.result).left.raw,pas.raw);
same("SAME source leaf inverse",sl.replace(ext,""),ps.right.raw);same("SAME audit leaf inverse",al.replace(ext,""),pas.right.raw);
same("source proof exact",ds.body.trim(),I.construction.proof.trim());
same("options unchanged",source.split("\n").filter(x=>x.startsWith("set_option ")).join("\n"),opts.join("\n"));
function span(s,n){const i=s.indexOf("private theorem "+n);if(i<0)throw Error(n);const t=s.slice(i),m=/\n(?:private )?(?:theorem|def) |\n#print |\nend /.exec(t.slice(1));return(m?t.slice(0,m.index+1):t).trimEnd()+"\n";}
for(const c of I.construction.copied){same("donor "+c.name,c.body,span(c.donor==="actualF6"?I.bodies.actual_f6:I.bodies.future,c.name));same("copy "+c.name,span(source,c.name),c.body);}
const fd=P.decl(I.bodies.actual_f6,"actual196_older_third_group3_f6_three_twelve");
same("literal transport segment",I.construction.transport_copy,fd.body.slice(fd.body.indexOf("  have hPQ :"),fd.body.indexOf("  have hSixForward :=")));
const atoms=[];function walk(n,path){if(n.kind==="and"){walk(n.left,path+".1");walk(n.right,path+".2");}else atoms.push({path,raw:n.raw});}walk(ps,"hCurrent");
for(const[n,r]of Object.entries(I.construction.projections)){same("parent projection "+n,atoms.find(x=>x.path===r.path)?.raw,r.raw);ck("used projection "+n,I.construction.proof.includes(r.path));}
ck("no fresh witness",!source.includes("canonical_exists"));ck("single original24 application",I.construction.proof.split("ActualElevenOlderThirdFourNongrowingHistory.actual196_older_third_four_nongrowing_history").length===2);
ck("all24 call arguments",I.construction.proof.includes("      "+pd.names.join(" ")));
function toks(s){let v="",depth=0,out=[];for(const c of s){if(/\s/.test(c)&&depth===0){if(v)out.push(v);v="";continue;}v+=c;if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;}if(v)out.push(v);ck("call delimiters",depth===0);return out;}
const args=toks(I.construction.proof.split("OlderThirdZeroDepartureCurrentTenth.physical_zero_departure_current_tenth\n")[1].split("\n  simpa only [← hNQ]")[0]),argmap=td.names.map((name,i)=>({position:i+1,name,term:args[i]}));
ck("all74 call arguments",args.length===74);
for(const[n,v]of Object.entries({g:"0",hEBack6:"hEBackQ",hM6:"hM6",hM7:"hM7",hX5:"hX5",hWBack6:"hBacks.1",hVBack6:"hBacks.2.1",hSBack6:"hBacks.2.2",hEGrow:"hEGrowQ",hED:"hEDNine"}))ck("binding "+n,argmap.find(x=>x.name===n)?.term===v);
ck("internal E cut",source.includes("have hEBack := growing_four_nine_to_fourteen_back"));
ck("internal upstream cuts",source.includes("have hBacks := zero_reflected_six"));
ck("conclusion-only zeros",!ds.domain.includes("hM6")&&!ds.domain.includes("hM7")&&!ds.domain.includes("hGroup"));
ck("both exit values preserved",ds.result.includes("∃ q, q≤10 ∧ 9 ≤ q")&&ds.result.includes("(columnSum f U) 9=0 ∨"));
ck("current D9 retained",ds.result.includes("7≤(columnSum d L) 9 ∧ (columnSum d L) 9≤11"));
function list(s){return JSON.parse(s.slice(s.indexOf("∈")+1).trim().replace(/[()]/g,""));}
const flatQ=list(I.construction.tables.find(x=>x.name==="fiveQuadruples").audit),flatX=list(I.construction.tables.find(x=>x.name==="remainingPairs").audit),qs=[],xs=[];
for(let i=0;i<flatQ.length;i+=4)qs.push(flatQ.slice(i,i+4));for(let i=0;i<flatX.length;i+=2)xs.push(flatX.slice(i,i+2));
ck("retained five quadruples",qs.length===5);ck("retained28 pairs",xs.length===28);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),M=[10,11,8,5,6,6],S=[5,5,14,2,3,3],V=[2,12,16,10,11,1],W=[1,6,8,5,5,10];
qs.forEach((x,i)=>ck("quadruple "+i,!eq(x[0],M)||(eq(x[1],S)&&eq(x[2],V)&&eq(x[3],W))));
xs.forEach((x,i)=>ck("X fifth "+i,!eq(x[0],W)||[7,16].includes(x[1][5])));
ck("one group0 quadruple",qs.filter(x=>eq(x[0],M)).length===1);ck("eight group0 pairs",xs.filter(x=>eq(x[0],W)).length===8);
const scalar=[];
for(const[name,q4,q5,next,want]of[["W",5,10,1,1],["V",11,1,3,0],["S",3,3,6,0]]){const states=[];
for(let l4=0;l4<2;l4++)for(let b6=0;b6<2;b6++){const l5=Math.floor((q4+l4)/10),l6=Math.floor((q5+l5)/10),b5=Math.floor((q5+b6)/10);if(2*q5+l5+b6-10*(l6+b5)===next)states.push({l4,l5,l6,b5,b6});}
ck("actual fifth relation "+name,states.length===2&&states.every(x=>x.b6===want));scalar.push({name,states});}
for(const[n,r]of Object.entries({sorry:/\bsorry\b/,admit:/\badmit\b/,axiom:/\baxiom\s+\w+/,unsafe:/\bunsafe\b/,native_decide:/\bnative_decide\b/,by_contra:/\bby_contra\b/}))ck("absent "+n,!r.test(source));
ck("correct orbit_add namespace",source.includes("LychrelCertificates.orbit_add"));ck("both axiom queries",source.includes("#print axioms "+I.endpoint)&&audit.includes("#print axioms "+fq));
const endpoints={schema:"p196-endpoints-v1",status:I.status,module:I.module,imports,endpoints:[{name:fq,arguments:24,domain:ds.domain,result:ds.result,source:pin(source),audit:pin(audit)}],dependencies:I.dependencies,native_runs:0};
const inverse={source_parent:pd.result,audit_parent:pa.result,source_domain:pd.domain,audit_domain:pa.domain,source_leaf_before:ps.right.raw,source_leaf_after:sl,audit_leaf_before:pas.right.raw,audit_leaf_after:al,extension:ext,arguments:argmap,projections:I.construction.projections};
const files={"ActualElevenOlderThirdZeroDepartureShortWindow.lean.txt":source,"ImportedAudit.lean.txt":audit,"ENDPOINTS.json":JSON.stringify(endpoints,null,2)+"\n","INVERSE.json":JSON.stringify(inverse,null,2)+"\n","PROOF.md":"# Actual group0 short exit\n\nStatus: SOURCE_ONLY_UNCOMPILED.\n\n"+I.findings.map(x=>"- "+x).join("\n")+"\n"};
const report={schema:"p196-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,checks_passed:checks.length,findings_count:I.findings.length,checks,findings:I.findings,inputs:Object.fromEntries(Object.entries(I.bodies).map(([k,v])=>[k,pin(v)])),outputs:Object.fromEntries(Object.entries(files).map(([k,v])=>[k,pin(v)])),arguments:argmap,scalar,dependencies:I.dependencies,history:I.pre_execution_history,no_graph_replay:true,native_runs:0,host_executions:0,provider_original_acquisitions:0,ref_mutations:0};
return{files,report};}