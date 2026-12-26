import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
function pin(s) {
  const b=Buffer.from(s,"utf8");
  return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),
    git_blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};
}
function verify(files,pin) {
  const checks=[];
  function check(name,condition,detail=null){if(!condition)throw new Error(name);checks.push({name,pass:true,...(detail===null?{}:{detail})});}
  const c=JSON.parse(files["CONSTRUCTION.json"]),m=JSON.parse(files["ENDPOINTS.json"]);
  const source=files["ElevenFiveFourMirroredFourNineInlet.lean.txt"],audit=files["ImportedAudit.lean.txt"];
  const compact=s=>s.replace(/\s+/g,"");
  check("module",c.module==="P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet");
  check("literal single import",source.split("\n").filter(s=>s.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore");
  check("metadata imports",JSON.stringify(m.imports)===JSON.stringify(c.imports));
  check("two public endpoints",c.names.length===2&&m.endpoints.length===2);
  const declarations=c.names.map((n,i)=>"theorem "+n+"\n"+c.argument_blocks[i]+" :\n"+c.goals[i]+" := by\n"+c.proofs[i]);
  const reconstructed=c.header+c.private_parts.join("\n")+"\n"+declarations.join("\n")+"\n"+c.prints+"\nend "+c.module+"\n";
  check("complete exact source reconstruction",reconstructed===source);
  check("construction source exact",c.source===source);
  check("construction audit exact",c.audit===audit);
  check("source pin",JSON.stringify(pin(source))===JSON.stringify({bytes:m.source.bytes,sha256:m.source.sha256,git_blob:m.source.git_blob}));
  check("audit pin",JSON.stringify(pin(audit))===JSON.stringify({bytes:m.audit.bytes,sha256:m.audit.sha256,git_blob:m.audit.git_blob}));
  check("public names literal",JSON.stringify([...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]))===JSON.stringify(c.names));
  check("no incomplete proof tokens",!/\b(sorry|admit|axiom|unsafe)\b/.test(source));
  check("no native decision tactic",!/\bnative_decide\b/.test(source));
  check("namespace closed",source.endsWith("end "+c.module+"\n"));
  check("source final LF",source.endsWith("\n")&&!source.endsWith("\n\n"));
  check("audit final LF",audit.endsWith("\n")&&!audit.endsWith("\n\n"));
  for(let i=0;i<2;i++){
    check("public header "+i,source.includes("theorem "+c.names[i]+"\n"+c.argument_blocks[i]+" :\n"+c.goals[i]+" := by\n"));
    check("full audit "+i,m.type_examples[i]==="example\n"+c.argument_blocks[i]+" :\n"+c.goals[i]+" := by\n  exact "+c.module+"."+c.names[i]+" "+c.arguments[i]+"\n");
    check("one metadata terminal LF "+i,m.type_examples[i].endsWith("\n")&&!m.type_examples[i].endsWith("\n\n"));
    check("print axiom "+i,c.prints.includes("#print axioms "+m.endpoints[i]+"\n"));
    check("exact proof body "+i,source.includes(c.proofs[i]));
  }
  check("batched renderer",audit===m.audit_header+m.type_examples.join("\n")+"\n"+c.prints);
  check("canonical renderer",audit===m.audit_header+m.type_examples.map(s=>s.trimEnd()).join("\n\n")+"\n\n"+c.prints);
  const inlet=files["context/InletCore.r1.lean.txt"],advance=files["context/FourteenAdvance.lean.txt"];
  check("exact Inlet source pin",pin(inlet).sha256==="db1c5a164ecd1182a227663e01001e26d5844847ba1fc7e149358e6374a58a86");
  check("exact accepted Fourteen source pin",pin(advance).sha256==="2f6b748ed942f15f3b685702280cc3f6456c0bf3a51a0656f4bfdc888287a3bc");
  const copied=["back_equation","growth_identity","incoming_a_base"];
  for(let i=0;i<3;i++){
    const helper=files["copied/"+copied[i]+".lean.txt"],origin=i<2?inlet:advance;
    check("copy exact body "+copied[i],origin.includes(helper.trimEnd()));
    check("source exact private body "+copied[i],c.private_parts[i]===helper&&source.includes(helper));
    check("copy declaration "+copied[i],helper.startsWith("private theorem "+copied[i]+" "));
  }
  const oldStart=inlet.indexOf("theorem actual_reflected_one_small_inlet\n"),oldEnd=inlet.indexOf("\n\ntheorem physical_five_four_mirrored_inlet",oldStart);
  const oldDecl=inlet.slice(oldStart,oldEnd),oldBy=oldDecl.indexOf(" := by"),oldColon=oldDecl.indexOf(" :\n");
  const oldArgs=oldDecl.slice(oldDecl.indexOf("\n")+1,oldColon),oldGoal=oldDecl.slice(oldColon+3,oldBy);
  check("point premises unchanged except upper11",compact(oldArgs.replace("(hUpper : u i ≤ 10)","(hUpper : u i ≤ 11)"))===compact(c.argument_blocks[0]));
  check("whole existing point conclusion",compact(oldGoal)===compact(c.goals[0]));
  check("point calls existing public API",c.proofs[0].includes("exact ElevenFiveFourMirroredInletCore.actual_reflected_one_small_inlet\n    u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hUpperTen"));
  check("private helper only new scalar",source.match(/^private theorem /gm).length===4);
  const scalar=files["new/eleven_input_impossible.lean.txt"];
  check("scalar exact",scalar===c.private_parts[3]);
  for(const fragment of ["(11+eta)/10=1","Nat.mod_add_div (11+eta) 10","(11+eta)%10=1+eta","t≤3","r≤8","(r+phi)/10=0","rw [hFinal] at hBack"])
    check("explicit boundary arithmetic "+fragment,scalar.includes(fragment));
  check("U11 first emission maximum",1+(1+1)===3);
  check("U11 second emission maximum",(3+1)+(3+1)===8);
  check("R boundary carry zero",Math.floor((8+1)/10)===0);
  for(const fragment of ["have hNotEleven : u i≠11","folded_emission_no_overflow u L i","folded_emission_no_overflow T L i","back_equation R L i","hEta hTheta hPhi hTF hRF hRBEquation","have hUpperTen : u i≤10"])
    check("actual boundary transport "+fragment,c.proofs[0].includes(fragment));
  check("all actual bit bounds",["carry_bounded u L","carry_bounded T L","carry_bounded R L"].every(s=>c.proofs[0].includes(s)));
  check("nongrowth admissibility",c.proofs[0].includes("NormalizationBridge.admissible_next u L hu")&&c.proofs[0].includes("NormalizationBridge.admissible_next T L hTAdm"));
  const incoming=c.argument_blocks[1];
  for(const fragment of ["(e u : Nat → Nat)","(hLE : L=E+1)","(heg : carry e E=1)","(heu : ∀ j, j<L → nextColumns e E j=u j)","(hi0 : 0<i) (hiE : i<E)","e (i-1)=1+9*carry e (E-(i-1))","carry e i=carry e (E-(i-1))"])
    check("incoming SAME-row premise "+fragment,incoming.includes(fragment));
  check("incoming no A or selected premise",!/\b(Admissible A|selected|hCover|hpal|orbit|NineRunState)\b/.test(incoming));
  check("incoming preserves whole point",c.goals[1].startsWith("    ("+c.goals[0]+") ∧\n"));
  for(const fragment of ["u i+carry e (E-(i-1))=output e i+1+carry e (E-i)","e i+carry e (E-i)=8+10*carry e (i+1)","e i=8+9*carry e (E-i)","carry e (i+1)=carry e (E-i)","e i=8 ∧ carry e (E-i)=0","e i=17 ∧ carry e (E-i)=1"])
    check("retained incoming conclusion "+fragment,c.goals[1].includes(fragment));
  check("growth exact prior index",c.proofs[1].includes("growth_identity e E i he heg hi0 hiE"));
  check("column equation actual",c.proofs[1].includes("have hColumn := column_equation e i"));
  check("existing scalar instantiated at8",c.proofs[1].includes("(carry e (E-(i+1))) (carry e (E-i)) (carry e (i+1)) 8"));
  check("upper11 derived, not extra physical premise",c.proofs[1].includes("have hUpper : u i≤11 := by omega")&&!incoming.includes("hUpper"));
  check("incoming point reused",c.proofs[1].includes("have hPoint := actual_reflected_one_upper_eleven u L i"));
  check("actual low recurrence",c.proofs[1].includes("change (e i+carry e i)/10=(e i+carry e (E-(i-1)))/10"));
  const p=JSON.parse(files["PROVENANCE.json"]);
  check("source-only status",p.status==="SOURCE_ONLY_NATIVE_PENDING"&&m.status==="SOURCE_ONLY_NATIVE_PENDING");
  check("no native or assignment search",p.native_execution===false&&p.assignment_search===false);
  check("review exact",pin(files["context/InletCore.R1_REVIEW.json"]).sha256===p.inlet_public_reuse.review.sha256);
  check("other Q9 row retained in scope",p.preservation.other_q_nine_survivor.includes("(3,6,14,9)"));
  return {schema:"p196-author-static-checks-v1",status:"PASS",count:checks.length,checks,source:pin(source),audit:pin(audit),scope:"Static byte/API/full2 audit and explicit boundary arithmetic only; no Lean or native execution."};
}

const packet=JSON.parse(readFileSync(process.argv[2],"utf8"));
const files=Object.fromEntries(Object.entries(packet.files).map(([path,value])=>[path,value.content]));
process.stdout.write(JSON.stringify(verify(files,pin),null,2)+"\n");
