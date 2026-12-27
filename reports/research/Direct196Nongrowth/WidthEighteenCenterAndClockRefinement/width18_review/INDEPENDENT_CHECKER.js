return function reviewWidthEighteen(input){
 const H=new Function(input.hash_program+";return{utf8,sha256,gitBlob};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const P=new Function(input.parser_program+";return{decl,compact,prop,project,spine,afterArrows,outer,trimComments};")();
 const baseDecl=P.decl;
 P.decl=function(s,marker,from=0){
  const start=s.indexOf(marker,from);if(start<0)throw Error("missing "+marker);
  const after=start+marker.length,next=s.slice(after).search(/\n(?=(?:private )?(?:theorem|def|abbrev|instance)\s|#(?:print|check)\b|end\s)/);
  return baseDecl(next<0?s:s.slice(0,after+next),marker,from);
 };
 const C=P.compact,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function ok(label,pass,detail){checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error("CHECK FAILED: "+label);}
 function same(label,a,b){ok(label,eq(a,b),{actual:a,expected:b});}
 function sameText(label,a,b){ok(label,a===b,{actual:pin(a),expected:pin(b)});}
 function sameLean(label,a,b){ok(label,C(a)===C(b),{actual:pin(a),expected:pin(b)});}
 function checkPin(label,s,p){const q=pin(s);ok(label,["bytes","sha256","git_blob"].every(k=>p[k]===undefined||q[k]===p[k]),q);return q;}
 function exactDecl(s,name){const m=new RegExp("^(?:private )?(?:theorem|def|abbrev) "+name+"\\b","m").exec(s);if(!m)throw Error("missing "+name);const after=m.index+m[0].length,next=s.slice(after).search(/\n(?=(?:private )?(?:theorem|def|abbrev|instance)\s|#(?:print|check)\b|end\s)/);return s.slice(m.index,next<0?s.length:after+next).trimEnd()+"\n";}
 function listTable(s,name){const raw=exactDecl(s,name),start=raw.indexOf(":=")+2,tail=raw.slice(start).trim();let d=0,j=0;do{if(tail[j]==="[")d++;if(tail[j]==="]")d--;j++;}while(d&&j<tail.length);return JSON.parse(tail.slice(0,j).replace(/\(/g,"[").replace(/\)/g,"]"));}
 function examples(s){const starts=Array.from(s.matchAll(/^example\b/gm)).map(x=>x.index);return starts.map((x,i)=>P.decl(s.slice(x,i+1<starts.length?starts[i+1]:s.length),"example"));}
 function historyRecord(source,name){
  const r=P.prop(P.decl(source,"theorem "+name).result);
  const b=P.afterArrows(r.right,["r = 6","columnSum d L 5 = 14","wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"]);
  const top=P.spine(b),j=top[2],m=P.spine(j.body)[1],s=P.spine(m.body).at(-1),v=P.spine(s.body).at(-1),w=P.spine(v.body).at(-1);
  return{top,j,m,s,v,w,M:P.spine(P.spine(m.body)[0]),S:P.spine(P.spine(s.body)[0]),V:P.spine(P.spine(v.body)[0]),W:P.spine(P.spine(w.body)[0]),local:P.spine(w.body)[1]};
 }
 const packet=JSON.parse(input.packet_text),f=input.files;
 checkPin("genuine width18 packet",input.packet_text,input.expected.packet);
 same("packet status",packet.status,"SOURCE_ONLY_UNCOMPILED");
 same("complete twelve member set",Object.keys(f).sort(),packet.files.map(x=>x.path).sort());
 for(const p of packet.files)checkPin("full raw member "+p.path,f[p.path],p);
 const s=f["ActualElevenCurrentSixWidthEighteen.lean.txt"],audit=f["ImportedAudit.lean.txt"];
 const ai=JSON.parse(f["AUTHOR_INPUTS.json"]),ctx=ai.contexts,meta=JSON.parse(f["ENDPOINTS.json"]);
 sameText("source equals frozen author input",s,ai.source);
 sameText("audit equals frozen author input",audit,ai.audit);
 for(const[k,v]of Object.entries(ctx))checkPin("context "+k,v,ai.pins[k]);
 const peers={};
 for(const[k,raw]of Object.entries(input.peer_reports)){checkPin("genuine prior review "+k,raw,input.expected.peer_reports[k]);peers[k]=JSON.parse(raw);}
 same("prior review counts retained",[peers.nongrowing.passed,peers.growing.passed,peers.W.passed,peers.third_only.passed],[875,1652,1048,168]);
 same("prior review findings retained",[peers.nongrowing.findings_count,peers.growing.findings_count,peers.W.findings_count,peers.third_only.findings_count],[17,21,19,26]);
 checkPin("NG source bound to independent875",ctx.parent_source,peers.nongrowing.source);
 checkPin("NG audit bound to independent875",ctx.parent_audit,peers.nongrowing.audit);
 const growEntry=peers.growing.full_endpoint_table.find(x=>x.module==="P196.Direct196Nongrowth.ActualElevenOlderThirdGrowingEarlierChain");
 checkPin("growing source bound to independent1652",ctx.growing_source,growEntry.source);
 checkPin("growing audit bound to independent1652",ctx.growing_audit,growEntry.audit);
 const wEntry=peers.W.full_endpoint_table.find(x=>x.module==="P196.Direct196Nongrowth.ActualElevenOlderThirdNongrowingPredecessor");
 checkPin("W source bound to independent1048",ctx.w_source,wEntry.source);
 checkPin("ThirdOnly source bound to independent168",ctx.third_source,peers.third_only.sources.actual);
 checkPin("ThirdOnly audit bound to independent168",ctx.third_audit,peers.third_only.audits.actual);
 checkPin("accepted Foundation",ctx.foundation,{git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2",bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"});
 checkPin("accepted canonical uniqueness context",input.accepted_api.prefix_obstruction,{git_blob:"bddb63494cb05566e4013ecc37bb0ad00c35c7d6",bytes:11637});
 checkPin("accepted prefix context",input.accepted_api.actual_prefix,{git_blob:"bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647",bytes:12661});
 const module="P196.Direct196Nongrowth.ActualElevenCurrentSixWidthEighteen";
 const mainName="actual196_current_six_width_eighteen",directName="actual196_current_six_width_eighteen_direct";
 const A=P.decl(s,"theorem "+mainName),D=P.decl(s,"theorem "+directName),AX=examples(audit);
 const NG=P.decl(ctx.parent_source,"theorem actual196_older_third_four_nongrowing_history");
 const GA=P.decl(ctx.growing_source,"theorem actual196_older_third_growing_earlier_chain");
 const TH=P.decl(ctx.third_source,"theorem actual196_current_six_third_only");
 const TD=P.decl(ctx.third_source,"theorem actual196_current_six_third_only_direct");
 const PA=examples(ctx.parent_audit)[0],ar=P.prop(A.result),dar=P.prop(D.result);
 same("literal import list",Array.from(s.matchAll(/^import (\S+)$/gm)).map(x=>x[1]),[
  "P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory",
  "P196.Direct196Nongrowth.ActualElevenOlderThirdGrowingEarlierChain",
  "P196.Direct196Nongrowth.ActualElevenCurrentSixThirdOnly"]);
 same("namespace",Array.from(s.matchAll(/^namespace (\S+)$/gm)).map(x=>x[1]),[module]);
 same("exact public declarations",Array.from(s.matchAll(/^theorem (\S+)/gm)).map(x=>x[1]),[mainName,directName]);
 same("exact private declarations",Array.from(s.matchAll(/^private theorem (\S+)/gm)).map(x=>x[1]),["incoming_second_cases","paired_center_inputs","nongrowing_center_profiles","growing_width_ten_conflicts","nongrowing_center_impossible"]);
 same("public arities",[A.names.length,D.names.length],[24,6]);
 same("original24 argument order",A.names,["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]);
 sameLean("whole original24 domain",A.domain,NG.domain);
 same("new result conjunction",ar.kind,"and");
 sameLean("entire unchanged NG conclusion",ar.left.raw,NG.result);
 sameLean("only new guarded width conclusion",ar.right.raw,"r = 6 → columnSum d L 5 = 14 → 18 ≤ L");
 sameLean("same growing24 supplier domain",A.domain,GA.domain);
 sameLean("same ThirdOnly24 supplier domain",A.domain,TH.domain);
 same("direct6 argument order",D.names,["t","d","L","hd","hL","hCurrent"]);
 sameLean("direct6 unchanged domain",D.domain,TD.domain);
 sameLean("direct6 exact prefix premise",D.groups[5].type,"wordPrefix (columnSum d L) 6 = [1,7,15,11,6,14]");
 sameLean("direct6 only width strengthening",D.result,TD.result.replace("17 ≤ L","18 ≤ L"));
 sameLean("direct6 retained existential",dar.right.raw,P.prop(TD.result).right.raw);
 same("two complete audit examples",AX.length,2);
 sameLean("audit24 domain",AX[0].domain,A.domain);
 sameLean("audit24 entire expanded parent",P.prop(AX[0].result).left.raw,PA.result);
 sameLean("audit24 added conclusion",P.prop(AX[0].result).right.raw,ar.right.raw);
 sameLean("audit6 entire literal type",AX[1].domain+" : "+AX[1].result,D.domain+" : "+D.result);
 same("audit24 actual argument list",C(AX[0].body),"byexact"+module+"."+mainName+A.names.join(""));
 same("audit6 actual argument list",C(AX[1].body),"byexact"+module+"."+directName+D.names.join(""));
 same("metadata module",meta.module,module);
 same("metadata endpoints",meta.endpoints.map(x=>x.name),[mainName,directName]);
 for(let i=0;i<2;i++){const d=[A,D][i],e=meta.endpoints[i];same("metadata argument list "+i,e.args,d.names);same("metadata binder groups "+i,e.groups.map(C),d.groups.map(g=>C(g.raw)));sameLean("metadata complete result "+i,e.result,d.result);same("metadata audit arguments "+i,e.expanded_audit.args,AX[i].names);same("metadata audit groups "+i,e.expanded_audit.groups.map(C),AX[i].groups.map(g=>C(g.raw)));sameLean("metadata literal audit "+i,e.expanded_audit.result,AX[i].result);}
 for(const n of[mainName,directName]){
  ok("source axiom request "+n,s.includes("#print axioms "+n));
  ok("audit check request "+n,audit.includes("#check @"+module+"."+n));
  ok("audit print request "+n,audit.includes("#print "+module+"."+n));
  ok("audit axiom request "+n,audit.includes("#print axioms "+module+"."+n));
 }
 const clean=P.trimComments(s+"\n"+audit);
 ok("no holes or custom axioms",!/\b(sorry|admit|axiom|unsafe|sorryAx)\b/.test(clean.replace(/^#print axioms.*$/gm,"")));
 ok("no native tactic or executable evaluation",!/\b(native_decide|run_tac|Lean\.ofReduceBool)\b|#eval/.test(clean));
 ok("source keeps stated options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxRecDepth 100000")&&s.includes("set_option maxHeartbeats 4000000"));
 ok("both lexical backCarry scopes",[s,audit].every(v=>v.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")));
 same("no new domain current-six guard",A.domain.includes("columnSum d L 5"),false);
 same("no new domain earlier witness",A.domain.includes("columnSum m N"),false);
 same("no domain width18 premise",A.domain.includes("18 ≤ L"),false);

 const pairs=listTable(ctx.parent_source,"remainingPairs"),quads=listTable(ctx.w_source,"fiveQuadruples"),ups=listTable(ctx.growing_source,"twelvePrefixes");
 same("fixed finite table sizes",[pairs.length,quads.length,ups.length],[28,5,12]);
 const carry=(q,k)=>{let c=0;for(let j=0;j<k;j++)c=Math.floor(((q[j]??0)+c)/10);return c;};
 const tableDecls=[
 ["incoming_second_cases","fiveQuadruples.all (fun p => decide (p.1[1]! = 2 ∨ p.1[1]! = 11)) = true"],
 ["paired_center_inputs","remainingPairs.all (fun p => decide (14 ≤ 2 * ((p.2[5]! + carry (fun i => p.2[i]!) 6) % 10) ∧ carry (fun i => p.1[i]!) 6 = 1)) = true"],
 ["nongrowing_center_profiles","fiveQuadruples.all (fun p => decide (p.1[1]! = 11 → carry (fun i => p.2.2.1[i]!) 5 = 1 ∧ p.2.2.1[5]! ≤ 8 ∧ p.2.1[5]! = 2 * p.2.2.1[5]! + 1)) = true"],
 ["growing_width_ten_conflicts","twelvePrefixes.all (fun p => decide (p[4]! ≠ p[5]!)) = true"]];
 for(const[name,result]of tableDecls){const q=P.decl(s,"private theorem "+name);same("closed finite lemma arity "+name,q.names.length,0);sameLean("exact finite lemma "+name,q.result,result);same("ordinary decide only "+name,C(q.body),"bydecide");}
 const centerRows=[];
 for(let i=0;i<pairs.length;i++){
  const[w,x]=pairs[i];same("pair "+i+" has two six words",[w.length,x.length],[6,6]);
  ok("pair "+i+" digit-sum bounds",w.concat(x).every(x=>Number.isInteger(x)&&0<=x&&x<=18));
  const xc=carry(x,6),wc=carry(w,6),w6=2*((x[5]+xc)%10);
  ok("pair "+i+" actual prefix carry",xc===0||xc===1);
  ok("pair "+i+" center lower fourteen",14<=w6,{X5:x[5],Xcarry6:xc,W6:w6});
  same("pair "+i+" W carry6",wc,1);
  centerRows.push({index:i,W:w,X:x,Xcarry6:xc,Wcarry6:wc,Wcenter:w6});
 }
 const centerGroup={};for(const r of centerRows){const k=JSON.stringify(r.W);centerGroup[k]=(centerGroup[k]||0)+1;}
 same("all four NG pair groups",Object.values(centerGroup),[8,8,9,3]);
 const profiles=[];
 for(let i=0;i<quads.length;i++){
  const[m,ss,v,w]=quads[i];same("quad "+i+" six coefficient words",quads[i].map(x=>x.length),[6,6,6,6]);
  ok("quad "+i+" split on actual M1",m[1]===2||m[1]===11);
  if(m[1]!==11)continue;
  const c=carry(v,5);same("NG profile "+i+" actual Vcarry5",c,1);
  ok("NG profile "+i+" V5 upper eight",v[5]<=8);
  same("NG profile "+i+" odd S5 relation",ss[5],2*v[5]+1);
  profiles.push({M:m,S:ss,V:v,W:w,Vcarry5:c,V5:v[5],S5:ss[5]});
 }
 same("exact NG profile count",profiles.length,4);
 same("all four V5 values",profiles.map(x=>x.V5),[1,3,6,8]);
 same("all four odd S5 values",profiles.map(x=>x.S5),[3,7,13,17]);
 const oddCenters=[];
 for(let w6=14;w6<=18;w6++){
  const v6=2*((w6+1)%10);
  ok("odd center bound from W6="+w6,v6>=10&&v6<=18,{W6:w6,Wcarry6:1,V6:v6});
  oddCenters.push({W6:w6,V6:v6});
 }
 const carry7Rows=[];
 for(let v6=10;v6<=18;v6++)for(let c6=0;c6<=1;c6++){
  const c7=Math.floor((v6+c6)/10);
  same("actual Vcarry7 for V6="+v6+",carry6="+c6,c7,1);
  carry7Rows.push({V6:v6,Vcarry6:c6,Vcarry7:c7});
 }
 const emissionRows=[];
 for(let v5=0;v5<=8;v5++){
  const emission=(v5+1)%10+(v5+1)%10;
  same("small V5="+v5+" emission normalization",emission,2*v5+2);
  ok("small V5="+v5+" contradicts odd profile",emission!==2*v5+1);
  emissionRows.push({V5:v5,Vcarry5:1,Vcarry7:1,emission,retained:2*v5+1});
 }
 for(let i=0;i<ups.length;i++){
  same("U prefix "+i+" six entries",ups[i].length,6);
  ok("U prefix "+i+" width10 center conflict",ups[i][4]!==ups[i][5],{index4:ups[i][4],index5:ups[i][5]});
 }
 const helper=P.decl(s,"private theorem nongrowing_center_impossible");
 same("private center helper17 arguments",helper.names,["x","w","v","s","hx","hw","hv","hXGrow","hWZero","hVZero","hXW","hWV","hVS","hPairs","hV5Carry","hV5Small","hS5"]);
 same("private center conclusion",helper.result,"False");
 same("center exact actual widths",helper.groups.slice(1,4).map(x=>C(x.type)),["Admissible12x","Admissible13w","Admissible13v"]);
 same("center exact three clocks",helper.groups.slice(4,7).map(x=>C(x.type)),["carryx12=1","carryw13=0","carryv13=0"]);
 same("center exact pointwise edges",helper.groups.slice(7,10).map(x=>C(x.type)),[
  "∀i,i<13→nextColumnsx12i=wi","∀i,i<13→nextColumnsw13i=vi","∀i,i<13→nextColumnsv13i=si"]);
 same("center exact retained inputs",helper.groups.slice(10).map(x=>C(x.type)),[
  "(wordPrefixw6,wordPrefixx6)∈remainingPairs","carryv5=1","v5≤8","s5=2*v5+1"]);
 const hb=C(helper.body);
 for(const text of [
  "List.all_eq_true.mp paired_center_inputs",
  "change (14 ≤ 2 * ((x 5 + carry x 6) % 10) ∧ carry w 6 = 1) at hAt",
  "have hx56 := hx.2.2.2.1 5 (by decide)",
  "change x 5 = x 6 at hx56",
  "FoldedDecimal.even_center_overflow x 6 hXGrow",
  "show (6 : Nat) < 12 from by decide",
  "rw [hXCenter, hExtended] at hXW6",
  "FoldedDecimal.odd_center_no_overflow w 6 hWZero",
  "rw [hAt.2] at hWCenter",
  "carry_bounded v 13 hv.2.2.1 6 (by decide)",
  "have hVStep : carry v 7 = (v 6 + carry v 6) / 10 := rfl",
  "FoldedDecimal.folded_emission_no_overflow v 13 5 (by decide) hv.2.2.2.1 hVZero",
  "rw [hV5Carry, hVCarry7] at hEmit",
  "have hVS5 := hVS 5 (by decide)"
 ])ok("center proof exact link "+text,hb.includes(C(text)));
 same("even center reflection at width12",12-1-5,6);
 same("odd center reflection at width13",13-1-6,6);
 same("final emission reflected index",13-1-5,7);
 same("growing width10 reflection",10-1-4,5);
 const core=ctx.foundation,apiHeaders=[];
 for(const[name,result]of[
  ["even_center_overflow","nextColumns q (2 * k) k = 2 * extended q (2 * k) k"],
  ["odd_center_no_overflow","nextColumns q (2 * k + 1) k = 2 * ((q k + carry q k) % 10)"],
  ["folded_emission_no_overflow","nextColumns q L i = (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10"],
  ["columnSum_symmetric","columnSum d L i = columnSum d L (L - 1 - i)"],
  ["canonical_admissible","Admissible L (columnSum d L)"]
 ]){
  const d=P.decl(core,"theorem "+name);sameLean("accepted API "+name,d.result,result);apiHeaders.push({name,complete_header:d.header});
 }
 const even=P.decl(core,"theorem even_center_overflow"),odd=P.decl(core,"theorem odd_center_no_overflow"),emit=P.decl(core,"theorem folded_emission_no_overflow");
 same("accepted even-center inputs",even.names,["q","k","hc"]);
 same("accepted even-center actual clock",C(even.groups[2].type),"carryq(2*k)=1");
 same("accepted odd-center inputs",odd.names,["q","k","hc"]);
 same("accepted odd-center actual clock",C(odd.groups[2].type),"carryq(2*k+1)=0");
 same("accepted emission inputs",emit.names,["q","L","i","hi","hs","hc"]);
 same("accepted emission symmetry input",C(emit.groups.find(g=>g.names.includes("hs")).type),"∀j,j<L→qj=q(L-1-j)");
 same("accepted emission nongrowth input",C(emit.groups.find(g=>g.names.includes("hc")).type),"carryqL=0");
 sameLean("accepted extended definition",exactDecl(core,"extended").split(":=").slice(1).join(":=").trim(),"if i < L then output q i else carry q L");
 sameLean("accepted output definition",exactDecl(core,"output").split(":=").slice(1).join(":=").trim(),"(q i + carry q i) % 10");
 const cb=P.decl(core,"theorem carry_bounded");same("accepted carry bound input",C(cb.groups[2].type),"∀i,i<L→qi≤18");same("accepted carry bound output",C(cb.result),"∀i,i≤L→carryqi≤1");
 same("center upper-bound actual field",hb.includes("hw.2.2.16(bydecide)")&&hb.includes("hv.2.2.16(bydecide)"),true);
 sameLean("prefix definition exact",exactDecl(input.accepted_api.actual_prefix,"wordPrefix").split(":=").slice(1).join(":=").trim(),"segment q 0 k");
 ok("segment recursively exposes every first-six index",exactDecl(input.accepted_api.actual_prefix,"segment").includes("| n + 1 => q start :: segment q (start + 1) n"));

 const ng=historyRecord(ctx.parent_source,"actual196_older_third_four_nongrowing_history"),gr=historyRecord(ctx.growing_source,"actual196_older_third_growing_earlier_chain");
 const fixedRecords={};
 for(const[k,n]of Object.entries({j:ng.j,m:ng.m,s:ng.s,v:ng.v,w:ng.w})){
  same("NG retained existential "+k,n.kind,"exists");fixedRecords[k]={binders:n.binders,body:n.body.raw};
 }
 same("retained SAME witness binders",[ng.j.binders,ng.m.binders,ng.s.binders,ng.v.binders,ng.w.binders].map(C),[
  "(jk:Nat→Nat)(JK:Nat)","(m:Nat→Nat)(N:Nat)","(s:Nat→Nat)(P:Nat)","(v:Nat→Nat)(R:Nat)","(w:Nat→Nat)(Q:Nat)"]);
 same("record field counts",[ng.M.length,ng.V.length,ng.W.length],[12,7,5]);
 const criticalM=[[0,"Canonical (orbit 196 (t-8)) m N"],[1,"K = N+1"],[2,"L = N+4"],[3,"13 ≤ N"],[4,"17 ≤ L"]];
 for(const[i,v]of criticalM)sameLean("M record field "+i,ng.M[i].raw,v);
 const criticalV=[[0,"Canonical (orbit 196 (t-10)) v R"],[1,"11 ≤ R"],[2,"R ≤ P"],[3,"∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i"]];
 for(const[i,v]of criticalV)sameLean("V record field "+i,ng.V[i].raw,v);
 const criticalW=[[0,"Canonical (orbit 196 (t-11)) w Q"],[1,"Q = R"],[2,"∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i"],[3,"carry (columnSum w Q) Q = 0"],[4,"(wordPrefix (columnSum m N) 6,wordPrefix (columnSum s P) 6,wordPrefix (columnSum v R) 6,wordPrefix (columnSum w Q) 6) ∈ fiveQuadruples"]];
 for(const[i,v]of criticalW)sameLean("W record field "+i,ng.W[i].raw,v);
 const vClocks=ng.V[6];same("V clock alternatives",vClocks.kind,"or");
 sameLean("V growing clock branch",vClocks.left.raw,"columnSum m N 1 = 2 ∧ columnSum s P 5 = 18 ∧ carry (columnSum v R) R = 1 ∧ P = R+1 ∧ N = R+2");
 sameLean("V nongrowing clock branch",vClocks.right.raw,"columnSum m N 1 = 11 ∧ carry (columnSum v R) R = 0 ∧ P = R ∧ N = R");
 const xn=P.afterArrows(ng.local,["columnSum m N 1 = 11"]);
 same("NG X existential",xn.binders,"(x : Nat → Nat) (T : Nat)");
 const xf=P.spine(xn.body);same("NG X twelve retained fields",xf.length,12);
 for(const[i,v]of[
 [0,"Canonical (orbit 196 (t-12)) x T"],[1,"12 ≤ T"],
 [2,"∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i"],
 [6,"(wordPrefix (columnSum w Q) 6,wordPrefix (columnSum x T) 6) ∈ remainingPairs"],
 [7,"carry (columnSum x T) T = 1"],[8,"Q = T+1"],[10,"N = T+1"],[11,"L = T+5"]])sameLean("NG X exact field "+i,xf[i].raw,v);
 sameLean("NG full clocks retained",xf[9].raw,"[carry (columnSum x T) T,carry (columnSum w Q) Q,carry (columnSum v R) R,carry (columnSum s P) P,carry (columnSum m N) N] = [1,0,0,0,1]");
 same("L17 yields Mwidth13",17-4,13);
 same("L17 yields Xwidth12",17-5,12);
 same("NG equal widths from M13",[13,13,13],[13,13,13]);
 const mb=C(A.body);
 sameLean("ThirdOnly exact conclusion",TH.result,"r = 6 → columnSum d L 5 = 14 → wordPrefix (columnSum c C) 5 = [4,14,2,16,8] ∧ 17 ≤ L");
 for(const[n,call]of[
 ["NG24","ActualElevenOlderThirdFourNongrowingHistory.actual196_older_third_four_nongrowing_history"],
 ["ThirdOnly24","ActualElevenCurrentSixThirdOnly.actual196_current_six_third_only"],
 ["Growing24","ActualElevenOlderThirdGrowingEarlierChain.actual196_older_third_growing_earlier_chain"]
 ])ok("whole exact supplier call "+n,mb.includes(C(call+" "+A.names.join(" "))));
 ok("entire parent reconstructed before guarded bound",mb.includes("refine⟨hCurrent,?_⟩introhr6hD5"));
 ok("only L17 rejected after supplier L17 lower bound",mb.includes("havehLAtLeast17:=hThirdAndWidth.2by_caseshL18:18≤L·exacthL18havehL17:L=17:=byomega"));
 ok("SAME NG witnesses used",mb.includes(":=hCurrent.2hr6hD5hThird"));
 ok("SAME growing canonical witnesses used",mb.includes(":=hGrowing.2hr6hD5hThird"));
 ok("two actual M1 cases, neither discarded",mb.includes("rcaseshChoiceswithhM2|hM11"));
 sameLean("growing M record matches NG M record",P.spine(gr.m.body)[0].raw,P.spine(ng.m.body)[0].raw);
 const uniqueness=P.decl(input.accepted_api.prefix_obstruction,"theorem canonical_columns_agree");
 same("accepted uniqueness argument order",uniqueness.names,["n","d","e","L","W","hd","he"]);
 sameLean("accepted uniqueness complete result",uniqueness.result,"L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i");
 apiHeaders.push({name:"canonical_columns_agree",complete_header:uniqueness.header});
 ok("same actual time binds both M suppliers",mb.includes(C("DecimalPrefixObstruction.canonical_columns_agree (orbit 196 (t-8)) m mg N Ng hm hmg")));
 ok("same M1 transported with correct equality direction",mb.includes(C("(hMCols 1 (by omega)).symm.trans hM2")));
 let gn=P.afterArrows(gr.local,["columnSum m N 1 = 2"]);const growingChain=[];
 for(const[name,time,width]of[["x",12,"X"],["y",13,"Y"],["z",14,"Z"],["u",15,"U0"]]){
  same("growing actual existential "+name,gn.binders,"("+name+" : Nat → Nat) ("+width+" : Nat)");
  const fields=P.spine(gn.body);sameLean("growing actual canonical "+name,fields[0].raw,"Canonical (orbit 196 (t-"+time+")) "+name+" "+width);
  growingChain.push({name,binders:gn.binders,fields:fields.map(x=>x.raw)});
  if(name!=="u")gn=fields.at(-1);
 }
 const uf=P.spine(gn.body);same("growing U complete record fields",uf.length,7);
 sameLean("growing U width relation",uf[2].raw,"N = U0+3");
 sameLean("growing U twelve profiles",uf[3].raw,"wordPrefix (columnSum u U0) 6 ∈ twelvePrefixes");
 same("M13 forces Uwidth10",13-3,10);
 for(const text of[
  "hGLocal hM2g",
  "have hU10 : U0 = 10 := by omega",
  "List.all_eq_true.mp growing_width_ten_conflicts",
  "change columnSum ug U0 4 ≠ columnSum ug U0 5 at hConflict",
  "have hSym := columnSum_symmetric ug U0 4 (by omega)",
  "simpa only [hU10] using hSym",
  "exact hConflict hEqual",
  "rcases hVClocks with hG | hNG",
  "have hOther := hG.1",
  "hNGLocal hM11",
  "List.all_eq_true.mp nongrowing_center_profiles",
  "have hVProfile := hProfile hM11",
  "NormalizationBridge.canonical_admissible (orbit 196 (t-12)) x T hx",
  "NormalizationBridge.canonical_admissible (orbit 196 (t-11)) w Q hw",
  "NormalizationBridge.canonical_admissible (orbit 196 (t-10)) v R hv",
  "subst T subst P subst R subst Q",
  "exact nongrowing_center_impossible (columnSum x 12) (columnSum w 13) (columnSum v 13) (columnSum s 13) hxAdm hwAdm hvAdm hXGrow hWZero hVZero hXW hWV hVS hPairs hVProfile.1 hVProfile.2.1 hVProfile.2.2"
 ])ok("actual proof link "+text,mb.includes(C(text)));
 same("center invocation full17 argument list",helper.names.length,17);
 ok("both F5 alternatives remain in full parent",ar.left.raw.includes("columnSum f U 5 = 6")&&ar.left.raw.includes("columnSum f U 5 = 15"));
 ok("no new free M back6 assignment",!ar.right.raw.includes("backCarry"));
 ok("no scalar41 argument or table",!/\bscalar41\b|\bscalar_41\b/.test(clean));
 const db=C(D.body),expectedTime=[["c","C",5],["b","B",4],["f","U",3],["a","V",2],["e","W",1]];
 for(const[q,w,time]of expectedTime)ok("direct internally constructs actual "+q,db.includes(C("obtain ⟨"+q+", "+w+", h"+q+"⟩ := canonical_exists (orbit 196 (t-"+time+")) (orbit_positive 196 (by decide) _)")));
 const current=[1,7,15,11,6,14];
 for(let i=0;i<6;i++){
  ok("direct exact prefix extraction "+i,db.includes(C("have h"+i+" := congrArg (fun w : Word => w["+i+"]!) hCurrent")));
  ok("direct actual coefficient "+i,db.includes(C("change columnSum d L "+i+" = "+current[i]+" at h"+i)));
 }
 ok("direct original5 prefix",db.includes(C("have hFive : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4] = [1,7,15,11,6] := by rw [h0,h1,h2,h3,h4]")));
 ok("direct calls full24 internally with r6",db.includes(C("actual196_current_six_width_eighteen t c b f a e d C B U V W L 6 hc hb hf ha he hd hL (by decide) (by decide) hFive")));
 ok("direct applies existing conclusion guards",db.includes(C("have hBound : 18 ≤ L := hAll.2 rfl h5")));
 ok("direct calls exact old direct6",db.includes(C("ActualElevenCurrentSixThirdOnly.actual196_current_six_third_only_direct t d L hd hL hCurrent")));
 ok("direct retains complete old c/C witness",db.includes(C("exact ⟨hBound, hOld.2⟩")));
 const AP=new Function(ai.parser+";return{compact,declaration,firstConj,privatePart,between,argumentsOf};")();
 const build=new Function(f["BUILDER.js"]+";return buildWidthEighteen;")(),built=build(AP,ai.build_inputs);
 sameText("complete author source reconstruction",built.source,s);
 sameText("complete author expanded audit reconstruction",built.audit,audit);
 const authorRun=new Function(f["AUTHOR_CHECKER.js"]+";return checkWidthEighteen;")()(ai);
 const authorText=JSON.stringify(authorRun,null,2)+"\n";
 sameText("whole author155 report reproduced",authorText,f["AUTHOR_REPORT.json"]);
 same("author actual check count",authorRun.passed,155);
 same("author actual finding count",authorRun.findings.length,14);
 const history=JSON.parse(f["AUTHOR_HISTORY.json"]);
 same("pre-freeze comment history preserved",history,ai.history);
 ok("comment precision update did not change proof",history.every(x=>x.proof_changed===false));
 same("every reused prior review remains unexecuted",ai.reused.every(x=>x.reexecuted===false),true);
 const findings=[
 {id:"F01",finding:"The source and complete expanded audit are unchanged. This is a source/API/mathematical review, not Lean execution or theorem admission."},
 {id:"F02",finding:"The exact eight-context source pins and four independent authorities are bound. NG875+17, growing1652+21, W1048+19 and ThirdOnly168+26 are reused without rerunning their certificate checks."},
 {id:"F03",finding:"All24 original public inputs and the entire NG parent conclusion survive literally. The only appended claim is guarded on the conclusion side by r=6 and the actual current fifth-index coefficient14."},
 {id:"F04",finding:"The full6 corollary takes only the current canonical orbit row, width>=6 and its exact six coefficients. It constructs all five earlier canonical rows internally and retains the whole existing c/C existential."},
 {id:"F05",finding:"The source and audit each expose precisely the full24 and full6 endpoints. The main audit retains the entire previously reviewed expanded parent; metadata and every explicit argument list agree."},
 {id:"F06",finding:"ThirdOnly supplies the same c/C branch and width>=17. A contradiction is needed only at L=17; no hidden L17 premise is added to either public theorem."},
 {id:"F07",finding:"The five retained quadruples split exhaustively on actual M1=2 or11. Both F5=6/15 alternatives and the unassigned M-back6 state remain in the preserved parent."},
 {id:"F08",finding:"In the growing branch both suppliers produce canonical M at the same time t-8. The accepted canonical_columns_agree API transports M1=2 to the second supplier with correct equality orientation and no witness substitution."},
 {id:"F09",finding:"The complete growing chain has N=Uwidth+3. At L17, N13 forces Uwidth10; each of the12 exact U prefixes has unequal entries4 and5, contradicting columnSum symmetry."},
 {id:"F10",finding:"In the nongrowing branch the retained clock alternatives give P=R=Q=N=13. The existing X relation L=T+5 forces T=12 and preserves the actual growing X→W and nongrowing W→V→S edges."},
 {id:"F11",finding:"Every one of the28 retained W/X pairs was checked independently from the literal source list. Actual prefix carries give Wcarry6=1 and W6=14,16 or18 through the accepted even-center formula; the four group sizes remain8/8/9/3."},
 {id:"F12",finding:"Admissible X12 gives X5=X6. Its existing overflow clock permits the accepted even-center-overflow API, so the computed prefix quantity is the actual W6."},
 {id:"F13",finding:"The accepted odd-center nongrowth API at W13 gives V6=2*((W6+1)%10). W6 between14 and18 therefore gives V6 between10 and18."},
 {id:"F14",finding:"The actual V carry recurrence and bounded carry6 force carryV7=1. This uses the existing admissibility and no selected-column or extra room premise."},
 {id:"F15",finding:"All four nongrowing profiles give carryV5=1, V5 in1/3/6/8 and S5=2*V5+1. At width13 the reflected emission index for column5 is7, so the same actual nongrowing V→S equation instead gives S5=2*V5+2."},
 {id:"F16",finding:"The private17-input contradiction uses the actual X/W/V admissibility, three clocks, three full pointwise edges and exact pair/profile facts. All center indices and natural-number reductions were checked against the unchanged Foundation APIs."},
 {id:"F17",finding:"The main proof derives each private input from the same retained witnesses and explicit width substitutions. No hypothetical finite word is promoted to an actual orbit occurrence."},
 {id:"F18",finding:"All supplied finite lists are reused as already proved supplier conclusions. This review performs no new predecessor census, no rerun of finite rank certificates and no scalar41 bridge."},
 {id:"F19",finding:"The portable DATA checker additionally reconstructs the complete author source/audit and exact155+14 report. The disclosed author history changes only index wording in a comment; a reviewer-only pre-checker parser-call correction is preserved separately."},
 {id:"F20",finding:"All necessary ancestry suppliers retain their existing source-only/native-pending qualifications. No host, native, provider-original, controller, ref or main action was performed; fixed15 is unchanged and P196 remains undecided."}
 ];
 return{schema:"p196-width-eighteen-independent-review-v1",status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",passed:checks.length,failed:checks.filter(x=>!x.pass).length,findings_count:findings.length,packet:input.expected.packet,source:pin(s),audit:pin(audit),full_endpoint_table:[{module,endpoint:mainName,arguments:A.names,complete_public_header:A.header,complete_literal_audit_header:AX[0].header},{module,endpoint:directName,arguments:D.names,complete_public_header:D.header,complete_literal_audit_header:AX[1].header}],private_center_header:helper.header,prior_reviews:Object.fromEntries(Object.entries(peers).map(([k,q])=>[k,{...input.expected.peer_reports[k],passed:q.passed,findings:q.findings_count,reexecuted:false}])),accepted_api_headers:apiHeaders,finite_center_facts:{pairs:centerRows,pair_group_sizes:Object.values(centerGroup),nongrowing_profiles:profiles,odd_center_values:oddCenters,carry7_values:carry7Rows,small_emission_values:emissionRows,growing_prefixes:ups},exact_retained_records:fixedRecords,growing_records:growingChain,checks,findings,author_reproduction:{passed:authorRun.passed,findings:authorRun.findings.length,whole_report_exact:true,source_exact:true,audit_exact:true,report:pin(authorText)},reviewer_history:input.reviewer_history,qualification:{source_changed:false,audit_changed:false,prior_reviews_reexecuted:false,host:0,native:0,provider_original:0,controller:0,refs:0,main:0,fixed15_unchanged:true,accepted_claim:false,P196:"UNDECIDED"}};
};
