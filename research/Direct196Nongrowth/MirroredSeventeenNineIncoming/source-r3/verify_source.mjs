function verifyE17R3Source(built,r2Source,originalPacket,audit,H){
 const checks=[],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name)},P=s=>{const v=H.utf8(s);return{bytes:v.length,sha256:H.sha256(v),git_blob:H.gitBlob(v)}},B=x=>typeof x==="string"?x:x.content;
 C("single old scalar proof block",r2Source.split(built.old_block).length-1===1);
 C("exact whole source forward replacement",r2Source.replace(built.old_block,built.new_block)===built.source);
 C("exact whole source reverse replacement",built.source.replace(built.new_block,built.old_block)===r2Source);
 C("scalar full declaration header unchanged",built.old_block.slice(0,built.old_block.indexOf(" := by\n")+7)===built.header&&built.new_block.startsWith(built.header));
 const oldOriginal=B(originalPacket.files["ElevenFiveFourMirroredSeventeenNineIncoming.lean.txt"]),unfold="  all_goals unfold MirroredSeventeenRows\n";
 C("R2 source exactly original plus41byte unfolding",r2Source.replace(unfold,"")===oldOriginal&&r2Source.split(unfold).length-1===1);
 C("complete full1 audit original literal",audit===B(originalPacket.files["ImportedAudit.lean.txt"])&&P(audit).git_blob==="cceb8c735315aa47574dbf707e2c315db7d849d6");
 const publicMarker="theorem physical_mirrored_seventeen_nine_incoming",tail=x=>x.slice(x.indexOf(publicMarker));
 C("whole public statement proof and axiom print unchanged",tail(built.source)===tail(r2Source)&&tail(r2Source)===tail(oldOriginal));
 const predicate=x=>x.slice(x.indexOf("def MirroredSeventeenRows"),x.indexOf("private theorem scalar_mirrored_seven_rows"));
 C("all seven exact correlated rows unchanged",predicate(built.source)===predicate(r2Source)&&predicate(r2Source)===predicate(oldOriginal));
 C("only original Foundation import",(built.source.match(/^import .+$/gm)||[]).join("\n")==="import P196.Foundations.LychrelDigitSums");
 for(const opt of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])C("unchanged option "+opt,built.source.split(opt).length-1===1&&r2Source.includes(opt));
 C("no admits custom axioms unsafe or native bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(built.source));
 C("full33argument imported application unchanged",audit.includes("physical_mirrored_seventeen_nine_incoming a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hAPreviousBack hABack hALow hUL hUB hTL hTB hRL hRB"));
 C("direct seven case introduction replaces full32 substitution",!built.new_proof.includes("subst ")&&!built.new_proof.includes("decide")&&!built.new_proof.includes("<;>\n"));
 C("goal predicate unfolded once before four value branches",built.new_proof.split("unfold MirroredSeventeenRows").length-1===1&&built.new_proof.includes("rcases hValues with hX | hX | hX | hX"));
 C("Q lower bound follows original four permitted Q values",built.new_proof.includes("have hQLower : 9≤q")&&built.new_proof.includes("rcases hAllowed with h9 | h10 | h11 | h14 <;> omega"));
 const named=[
 ["x9 forced eta1 theta0 phi1",["hEtaOne : eta=1","hTNine : t=9","hThetaZero : theta=0","hRNine : r=9","hPhiOne : phi=1"]],
 ["x12 short T R bounds",["hTBounds : 4≤t ∧ t≤5","hRBounds : 9≤r ∧ r≤12","hTFour : t=4"]],
 ["x13 eta0 branch",["hTSix : t=6","hRBounds : 13≤r ∧ r≤14","hRFourteen : r=14","hThetaOne : theta=1"]],
 ["x13 eta1 branch",["hTSeven : t=7","hRValue : r=15+theta","hRFifteen : r=15","hPhiCases : phi=0 ∨ phi=1"]],
 ["x14 eta0 branch",["hTEight : t=8","hRValue : r=17+theta","hRSeventeen : r=17","hPhiZero : phi=0"]]
 ];for(const[n,ss]of named)C(n,ss.every(s=>built.new_proof.includes(s)));
 const rows=[[9,9,9,9,1,0,1,0,1,0],[12,4,9,9,0,0,1,1,0,0],[13,6,14,9,0,1,1,1,0,1],[13,7,15,10,1,0,0,1,0,1],[13,7,15,11,1,0,1,1,0,1],[14,8,17,14,0,0,0,1,0,1],[14,9,9,9,1,0,1,1,1,0]];
 for(const [i,[x,t,r,q,e,th,ph,ul,tl,rl]]of rows.entries()){
 C("declared row satisfies original equations "+i,e<=1&&th<=1&&ph<=1&&Math.floor((x+e)/10)===1&&Math.floor((t+th)/10)===0&&Math.floor((r+ph)/10)===1&&t===x%10+(x+e)%10&&r===(t+1)%10+(t+th)%10&&q===r%10+(r+ph)%10&&ul===Math.floor(x/10)&&tl===Math.floor((t+1)/10)&&rl===Math.floor(r/10)&&[9,12,13,14].includes(x)&&[9,10,11,14].includes(q));
 }
 const findings=["The R2 timeout occurs in the private scalar declaration after4,000,000heartbeats; no accepted object or theorem is available from it.","The R3 repair changes only that private proof body and retains the complete scalar statement, seven correlated rows, every other private proof, public33arguments, public proof and full3630audit.","The new proof derives the permitted Q lower bound and splits only the four original x values, then the necessary eta/phi subcases.","x9 forces the all9 row and eta1/theta0/phi1 directly from quotient equations.","x12 gives4<=T<=5 and9<=R<=12; Q>=9 forcesR9, thenT4/eta0/theta0/phi1.","x13 with eta0 forcesT6/R14/theta1/phi1; eta1 forcesT7/R15/theta0, preserving both phi0/Q10 andphi1/Q11.","x14 with eta0 forcesT8/R17/theta0/phi0/Q14; eta1 forcesT9/R9/theta0/phi1/Q9.","The author checked only the seven already declared rows against the exact fixed predicate. No new state-space, orbit or assignment search was performed; completeness remains the Lean proof obligation.","The original caps/toolchain/axiom policy remain unchanged. Native compilation/replay/full imported audit are still required."];
 return{schema:"p196-e17-r3-author-private-proof-review-v1",status:"PASS_AUTHOR_EXACT_PRIVATE_PROOF_REPLACEMENT_NATIVE_PENDING",module:"P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming",endpoints:["P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming.physical_mirrored_seventeen_nine_incoming"],source:P(built.source),audit:P(audit),public_arguments:33,check_count:checks.length,checks,all_checks_pass:true,findings_count:findings.length,findings,declared_rows:rows,execution:{native:0,checker:0,python:0,new_assignment_search:0,provider_original:0}};
}
