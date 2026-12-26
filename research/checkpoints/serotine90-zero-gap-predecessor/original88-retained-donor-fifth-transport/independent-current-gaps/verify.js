"use strict";
function verifyOriginal88FifthTransportPeer(I){
 const U=Function(I.byte_utility.raw+"\nreturn P196RawDataBytes;")(),checks=[],cache=new Map();
 const id=s=>{if(!cache.has(s))cache.set(s,U.rawIdentity(U.utf8Encode(s)));return cache.get(s);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass)=>checks.push({name,pass:!!pass});
 const match=(s,p)=>{const x=id(s);return x.computed_git_blob===p.git_blob&&(p.bytes===undefined||x.bytes===p.bytes)&&(p.sha256===undefined||x.sha256===p.sha256);};
 check("independent input",I.schema==="p196-original88-fifth-transport-independent-input-v1"&&I.reviewer==="/root/current_gaps");
 check("byte utility",id(I.byte_utility.raw).computed_git_blob==="61094a018a439ca09337395e61977ffd1612c009");
 check("exact whole5252 packet",match(I.packet.raw,I.packet)&&I.packet.git_blob==="5252ae6558b350b662825110f3632cd8fa1e55ec");
 const A=JSON.parse(I.packet.raw),files={};
 check("complete40 files",A.files.length===40);
 for(const r of A.files){check("whole file identity "+r.path,match(r.content,r));files[r.path]=r.content;}
 const P=Function(files["checking/TYPE_STRUCTURE_PARSER.js"]+";return {declaration,parseExpression,flattenRight,normalized,maskComments,lex};")();
 const s=files["source/Source35RetainedDonorFifth.lean"],d=P.declaration(s,"same_retained_donor_fifth");
 const D=P.declaration(files["dependencies/P196Research82/Source35OriginalRowIdentification.lean"],"DonorNongrowingRows","def");
 const B=P.declaration(I.historical_definition.raw,"DonorNongrowingRows","def");
 const n=P.normalized, count=(s,x)=>s.split(x).length-1;
 const canon=x=>{const z=P.parseExpression(x).root;const f=q=>q.kind==="atom"?n(q.raw):q.kind==="∃"||q.kind==="∀"?[q.kind,n(q.binder),f(q.body)]:q.kind==="empty"?[]:[q.kind,f(q.left),f(q.right)];return f(z);};
 const eq=(a,b)=>same(canon(a),canon(b));
 check("exact selected source",id(s).computed_git_blob==="85e756170d855889076d8d7137ebfc0e48f68d35");
 const expectNames=["T","L","e","q","z","dy","dx","a","u","v","w","H","hL","hRows","he","hq4","hwOne"];
 check("seventeen arguments",d.arguments.length===17);
 for(let i=0;i<expectNames.length;i++)check("caller"+(i+1),d.arguments[i].name===expectNames[i]);
 check("literal full17 expected type",files["bindings/FULL17_EXPECTED_TYPE.lean.txt"]===d.header+"\n");
 check("generic width only6",n(d.arguments[12].type)==="6 ≤ L");
 check("complete donor caller",n(d.arguments[13].type)==="DonorNongrowingRows T L q z dy dx a u v w H");
 check("e bound",n(d.arguments[14].type)==="e ≤ 1");
 check("only supplied q fifth",n(d.arguments[15].type)==="columnSum q L 4 = 2 + 9 * e");
 check("explicit w selection",n(d.arguments[16].type)==="w = 1");
 check("no u0 or requested a fifth premise",!d.arguments.some(a=>/u\s*=\s*0|columnSum a/.test(a.type)));
 const body=D.proof.replace(/^\s*:=\s*/,""),fields=P.flattenRight(P.parseExpression(body).root,"∧");
 const alpha=JSON.parse(files["bindings/ORIGINAL88_DONOR38_ALPHA_BINDING.json"]);
 const original=P.flattenRight(P.parseExpression(files["bindings/ORIGINAL88_SELECTED_DONOR38.lean.txt"]).root,"∧");
 check("complete original38 bodies",fields.length===38&&original.length===38&&alpha.fields.length===38);
 const rename=raw=>P.lex(raw).map(t=>Object.hasOwn(alpha.rename,t.v)?alpha.rename[t.v]:t.v).join(" ");
 for(let i=0;i<38;i++){
   check("actual donor original38 alpha "+(i+1),eq(rename(fields[i].raw),original[i].raw)&&eq(fields[i].raw,alpha.fields[i].source35_definition)&&eq(original[i].raw,alpha.fields[i].original88));
 }
 check("whole definition copy",files["bindings/WHOLE_DONOR38_DEFINITION.lean.txt"].startsWith(D.header+" "+D.proof.trimStart().split("\n\n/--")[0]));
 const result=P.flattenRight(P.parseExpression(d.result).root,"∧");
 const expected=[
 "DonorNongrowingRows T L q z dy dx a u v w H",
 "columnSum z L 4=1+4*e","carry (columnSum z L) 5=0","carry (columnSum z L) (L-5)=e",
 "columnSum dy L 4=2*e","carry (columnSum dy L) 5=0","carry (columnSum dy L) (L-5)=0",
 "columnSum dx L 4=e","carry (columnSum dx L) 5=0","carry (columnSum dx L) (L-5)=0",
 "columnSum a (L-1) 4=9+e","carry (columnSum a (L-1)) 5=1",
 "(e=0→carry (columnSum a (L-1)) ((L-1)-5)=1)"
 ];
 check("thirteen complete result fields",result.length===13);
 for(let i=0;i<13;i++)check("physical result "+(i+1),eq(result[i].raw,expected[i]));
 check("retained original hRows",s.includes("have hCopy := hRows")&&s.includes("exact ⟨hRows,hzOut.1"));
 const audits=[
 ["audit/Source35RetainedDonorFifth.expanded_full17.lean",17,"42159e4d624478f44d5e22db2294abcc9f08ce53"],
 ["audit/OLD38_FULL17_PROJECTION.lean",17,"e1438ff8b9bbc4b3b0b28817bf6022745dcf7872"],
 ["audit/ORIGINAL88_CONTEXT_FULL18.lean",18,"1b0985ac49fec14844d97207a7869c5335b8d051"]];
 for(const [path,num,pin]of audits){const raw=files[path],a=P.declaration(raw.replace(/^example/m,"theorem audit"),"audit");
   check("audit whole identity "+path,id(raw).computed_git_blob===pin);
   check("full audit arity "+path,a.arguments.length===num);
   check("single public supplier call "+path,count(a.proof,"P196Research82.Source35RetainedDonorFifth.same_retained_donor_fifth")===1);
   check("audit axioms request "+path,raw.includes("#print axioms P196Research82.Source35RetainedDonorFifth.same_retained_donor_fifth"));
   if(num===17){for(let i=0;i<17;i++)check("full17 audit binder "+path+"/"+i,a.arguments[i].name===d.arguments[i].name&&(i===13?eq(a.arguments[i].type,body)||eq(a.arguments[i].type,d.arguments[i].type):eq(a.arguments[i].type,d.arguments[i].type)));}
   else{
    check("original eighteen names",same(a.arguments.map(x=>x.name),["t","K","e13","f13","u17c","v17c","w17c","H17c","x13","p14c","q15c","r16c","a17c","hK","hRows","he","hPrefix","hwOne"]));
    check("original width",n(a.arguments[13].type)==="28 ≤ K");
    check("original sixth prefix",n(a.arguments[16].type)==="wordPrefix ( columnSum x13 ( ( K - 1 ) - 1 ) ) 6 = [ 10 , 4 , 4 , 12 , 2 + 9 * e13 , 8 + 9 * f13 ]");
    check("no added age or canonical input",!a.arguments.some(x=>/≤ t|Canonical|u17c\s*=\s*0/.test(x.type)));
    check("same original rows in full call",a.proof.includes("t ((K-1)-1) e13 x13 p14c q15c r16c a17c u17c v17c w17c H17c"));
    check("fifth is projected from retained prefix",a.proof.includes("have hFourth")&&a.proof.includes("hList).2).2).2).2).1"));
   }
 }
 const copies=JSON.parse(files["bindings/PRIVATE_LITERAL_COPIES.json"]);
 check("four private literal declarations",copies.copies.length===4);
 function block(raw,name){const m=raw.match(new RegExp("^private (?:theorem|structure) "+name+"(?=\\s|\\()","m"));if(!m)return null;let t=raw.slice(m.index),k=t.slice(1).search(/^(?:private (?:theorem|structure)|theorem|#print|end )/m);return(k<0?t:t.slice(0,k+1)).trimEnd()+"\n";}
 for(const r of copies.copies)check("private exact "+r.name,block(s,r.name)===block(files["provenance/PRIVATE_HELPER_DONOR_B280.lean"],r.name)&&block(s,r.name)===r.body&&match(r.body,r));
 for(const needle of [
 "folded_step (columnSum z L) L 4 0 0 (2+9*e) hzAdm hzNG",
 "folded_step (columnSum dy L) L 4 1 0 (1+4*e) hdyAdm hdyNG",
 "folded_step (columnSum dx L) L 4 0 0 (2*e) hdxAdm hdxNG",
 "have hHOne : H = 1 := hwH hwOne",
 "growth_at (columnSum a (L-1)) (L-1) 4 haAdm haG",
 "change e+10*(carry (columnSum a (L-1)) 5+1) =",
 "columnSum a (L-1) 4+9+1+1 at haLabel",
 "have haLowRange := decimal_quotient_bounds _ _ ga.low",
 "have haHighRange := decimal_quotient_bounds _ _ ga.high",
 "have haLowBound := ga.next_low_bound",
 "have haHighBound := ga.next_high_bound",
 "have haSourceBound := ga.source_bound",
 "simpa only [show K-(j-1)=K-j+1 by omega",
 "show K-1-(j-1)=K-j by omega] using prior",
 "rw [prior'] at label"
 ])check("reviewed scalar source "+needle,s.includes(needle));
 check("three bit splits only",count(d.proof,"have hCases : e=0 ∨ e=1")===3);
 check("all nongrowing local quotient bounds",count(d.proof,"have hLowRange := decimal_quotient_bounds _ _ el")===3&&count(d.proof,"have hHighRange := decimal_quotient_bounds _ _ eh")===3);
 const clean=P.maskComments(s);
 for(const token of ["sorry","admit","axiom","unsafe","native_decide","by_contra","norm_num","previous_columns","representation_next"])check("absent unauthorized token "+token,!new RegExp("\\b"+token+"\\b").test(clean));
 check("no resource override",!/max(?:RecDepth|Heartbeats)/.test(clean));
 const graph=JSON.parse(files["DEPENDENCY_MANIFEST.json"]),seen=new Set();
 check("six exact project nodes",graph.nodes.length===6);
 for(const node of graph.nodes){const raw=files[node.path],imports=[...P.maskComments(raw).matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  check("selected dependency "+node.module,match(raw,node)&&same(imports,node.imports)&&imports.every(x=>x==="Std"||seen.has(x)));seen.add(node.module);
 }
 check("historical babc identity",match(I.historical_definition.raw,I.historical_definition));
 check("identical donor definition only",D.header===B.header&&D.proof===B.proof);
 const selected=files["dependencies/P196Research82/Source35OriginalRowIdentification.lean"];
 check("one changed public premise disclosed",I.historical_definition.raw.replace("(hT : 110 ≤ T)","(hT : 18 ≤ T)")===selected&&count(I.historical_definition.raw,"(hT : 110 ≤ T)")===1);
 const built=Function(files["construction/BUILD.js"]+";return build;")()(files);
 check("four exact assembled artifacts",Object.keys(built).length===4&&Object.entries(built).every(([p,r])=>r===files[p]));
 const author=Function(files["checking/CHECK_SOURCE.js"]+";return check;")()(files);
 check("author219 byte exact",JSON.stringify(author)===JSON.stringify(JSON.parse(files["checking/CHECK_SOURCE_OUTPUT.json"]))&&author.checks===219&&author.failed===0);
 check("nine explicit mathematical review sections",I.mathematical_read.length===9&&I.mathematical_read.every(x=>x.section&&x.finding));
 check("qualification source only",I.qualification.source_only&&!I.qualification.native_executed&&!I.qualification.proof_sources_changed&&!I.qualification.global12_projection&&!I.qualification.original88_whole_source_read&&I.qualification.original88_route_evidence_read&&!I.qualification.provider_or_archive_acquisition&&!I.qualification.accepted_proof_replay);
 return{status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks:checks.length,failed:checks.filter(x=>!x.pass),scope:{new_modules:1,full_public_endpoints:1,explicit_arguments:17,full_audits:[17,17,18],old_donor_fields:38,new_transport_fields:12,source_nodes:6},author:{checks:219,exact:JSON.stringify(author)===JSON.stringify(JSON.parse(files["checking/CHECK_SOURCE_OUTPUT.json"]))},native_executed:false,provider_actions:false,results:checks};
}
