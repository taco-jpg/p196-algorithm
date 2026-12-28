import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";

const project="/workspace/scratch/5c8c105226cc";
const base="calculation/direct196_odd_overflow_5c8c/proof_extensions/B_odd_gap_eleven_third_nine_prefix_witness";
const read=p=>fs.readFileSync(path.join(project,p),"utf8");
const readNew=n=>read(path.join(base,n));
const sha=s=>crypto.createHash("sha256").update(s).digest("hex");
const git=s=>crypto.createHash("sha1").update(Buffer.from("blob "+Buffer.byteLength(s)+"\0")).update(s).digest("hex");
const pin=(p,s)=>({path:p,bytes:Buffer.byteLength(s),sha256:sha(s),git_blob:git(s)});
const checks=[];
const check=(name,pass,details={})=>checks.push({name,pass:Boolean(pass),details});
const source=readNew("BOddGapElevenThirdNinePrefixWitness.lean.txt");
const audit=readNew("BOddGapElevenThirdNinePrefixWitness.full2.audit.lean.txt");
const manifest=JSON.parse(readNew("manifest.json"));
const deps=JSON.parse(readNew("dependencies.json"));
const types=JSON.parse(readNew("public_types.json"));
const foreign=JSON.parse(readNew("foreign_interfaces.json"));
const literals=JSON.parse(readNew("literal_argument_checks.json"));
const payloads=fs.readdirSync(path.join(project,base)).sort().map(n=>pin(path.join(base,n),readNew(n)));
check("selected complete source",Buffer.byteLength(source)===4041&&sha(source)==="9b1c45101611c5a0a598789d37af9aca08c9c07dad50124a8735dc77c33a3412");
check("selected complete full2 audit",Buffer.byteLength(audit)===1304&&sha(audit)==="84d96881563d9768baa94440e5c8a697cd54f0074ea69f03e72bd65cdb7ae99f");
check("ten complete candidate files",payloads.length===10);
for(const f of manifest.files){
 const s=read(f.path);
 check("manifest body "+path.basename(f.path),Buffer.byteLength(s)===f.bytes&&sha(s)===f.sha256&&git(s)===f.git_blob);
}
const allRefs=[...deps.references,...deps.context_only_sources,deps.proof_reuse];
const refs=[];
for(const r of allRefs){
 const p=r.path||r.source_path,s=read(p);
 refs.push(pin(p,s));
 check("complete supplier body "+path.basename(p),Buffer.byteLength(s)===r.bytes&&sha(s)===r.sha256&&git(s)===r.git_blob);
}
const provider=read(deps.selected_direct_provider.local_source);
const providers=Object.fromEntries(deps.references.map(r=>[r.name,read(r.path)]));
const proofOld=read(deps.proof_reuse.source_path);
const norm=s=>s.replace(/\s+/g,"");
const header=(s,n)=>{const m=new RegExp("^(?:private )?theorem "+n+"\\b","m").exec(s);if(!m)throw Error(n);return s.slice(m.index,s.indexOf(":=",m.index)).trimEnd();};
const publicNames=[...source.matchAll(/^theorem (\w+)\b/gm)].map(m=>m[1]);
check("two public theorems and no new definitions",publicNames.length===2&&!/^def |^abbrev |^structure |^inductive /m.test(source));
check("exact sole import",JSON.stringify([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))===JSON.stringify([deps.direct_import]));
check("strict source options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
check("strict audit options",audit.includes("set_option autoImplicit false")&&audit.includes("set_option Elab.async false"));
check("no proof hole or execution escape",!/\b(?:sorry|admit|native_decide|run_tac)\b|^axiom |^unsafe /m.test(source));
const fq=publicNames.map(n=>"Direct196Overflow.BOddGapElevenThirdNinePrefixWitness."+n);
check("source reports exact public endpoints",JSON.stringify([...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(fq));
check("audit reports exact public endpoints",JSON.stringify([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(fq));
const auditEntries=[...audit.matchAll(/^#check \(([\w.]+) :\n([\s\S]*?)\)\n(?=\n#(?:check|print)|\s*$)/gm)];
check("two complete audit statements",auditEntries.length===2);
for(let i=0;i<publicNames.length;i++){
 const n=publicNames[i],h=header(source,n),a=auditEntries[i],record=types.endpoints[i];
 const expected="∀ "+h.replace(new RegExp("^theorem "+n+"\\s*"),"").replace(/\)\s*:\s*/, "), ");
 check("complete type audit "+n,!!a&&a[1]===fq[i]&&norm(a[2])===norm(expected),{source_header:h,audit_type:a?.[2]});
 check("stored complete header "+n,record.name===fq[i]&&record.source_header===h&&audit.includes(record.complete_audit_statement));
}
const fragment=s=>{const i=s.indexOf("private theorem nine_suffix"),j=s.indexOf("\n\n",i);return s.slice(i,j).trimEnd()+"\n";};
const suffix=fragment(source);
check("entire private suffix copied byte exactly",suffix===fragment(proofOld)&&Buffer.byteLength(suffix)===570&&sha(suffix)==="d4f312058ed65cb707cddfa0fd8262627e030d5d9de23708c0e9bb8b84373a19");
check("private proof reuse attributed",deps.proof_reuse.entire_lemma_copied_byte_exact===true&&deps.proof_reuse.imported===false&&source.includes("copied exactly from the prior centre2 witness"));
for(const x of foreign.semantic_suppliers){
 const body=providers[x.provider];
 check("complete semantic interface "+x.name,!!body&&body.includes(x.complete_text+(x.kind==="theorem"?" :=":"")),{complete_text:x.complete_text});
}
for(const x of foreign.context_only){
 const r=deps.context_only_sources.find(r=>read(r.path).includes("theorem "+x.name));
 check("context-only complete interface "+x.name,!!r&&header(read(r.path),x.name)===x.header);
}
check("exact low and high projections",providers.InverseFibers.includes("def low (p : State) : Nat := p.val / 2")&&providers.InverseFibers.includes("def high (p : State) : Nat := p.val % 2"));
check("fixed State and Symbol domains",providers.InverseFibers.includes("abbrev State := Fin 4")&&providers.InverseFibers.includes("abbrev Symbol := Fin 19"));
const cases=[
 ["prefix2",2,0,0,1],["prefix17",17,0,1,8],["prefix14",14,1,2,17],
 ["pre_switch_loop",9,2,2,9],["first9",9,2,0,4],["second9",9,0,1,4],
 ["post_switch_loop",9,1,1,9],["suffix4",4,1,2,12],["suffix7",7,2,0,3],
 ["first12",12,0,0,6]
];
const low=p=>Math.floor(p/2),high=p=>p%2;
const scalar=cases.map(([name,s,p,q,x])=>{
 const values={source_bound:x<19,low_quotient:Math.floor((x+low(p))/10),required_low:low(q),high_quotient:Math.floor((x+high(q))/10),required_high:high(p),output:(x+low(p))%10+(x+high(q))%10,required_output:s};
 const pass=values.source_bound&&values.low_quotient===values.required_low&&values.high_quotient===values.required_high&&values.output===s;
 const authored=literals.local_unique_records.find(r=>r.name===name);
 check("supplied Local "+name,pass&&!!authored&&authored.output===s&&authored.from_state===p&&authored.to_state===q&&authored.input===x,values);
 return{name,output:s,from_state:p,to_state:q,input:x,...values,pass};
});
check("ten supplied distinct records only",cases.length===10&&literals.local_unique_records.length===10);
check("twelve syntactic Local proof occurrences",(source.match(/by decide/g)||[]).length===12&&literals.syntactic_local_occurrences===12);
const terminal={source:2,state:0,normalized_target:2,source_bound:2<19,even:2%2===0,exit:Math.floor((2+low(0))/10),required_exit:high(0),residue:(2+low(0))%10};
check("original terminal Center 2 state0 source2",terminal.source_bound&&terminal.even&&terminal.exit===terminal.required_exit&&terminal.residue===terminal.normalized_target,terminal);
const add=(...xs)=>xs.reduce((a,b)=>a.map((v,i)=>v+b[i]),[0,0,0]);
const scale=(a,n)=>a.map(v=>v*n);
const P=[0,0,3],A=[1,0,1],S=[0,0,2],B=[0,1,0],T=[0,0,4],N=[1,1,3],M=[1,1,5];
const fHalf=add(P,N,T),gHalf=add(P,A,S,B,T),width=add(scale(gHalf,2),[0,0,1]);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
check("nine-block symbolic identity",eq(add(A,S,B),N));
check("equal full half lengths",eq(fHalf,gHalf)&&eq(fHalf,[1,1,10]));
check("exact own width 2m+11",eq(width,add(scale(M,2),[0,0,11])));
check("true centre index m+5",eq(gHalf,add(M,[0,0,5])));
check("neighbor index m+4",eq(add(gHalf,[0,0,-1]),add(M,[0,0,4])));
check("positive initial loop is j+1",source.includes("List.replicate (j+1) 9 ++ [4,4]"));
check("successor index explicitly preserved",source.includes("have hindex : (j+1)+k+3=(j+k+3)+1 := by omega"));
check("same second supplier parameter",source.includes("simpa only [Nat.add_assoc] using second_centre_four (j+k+3)"));
check("original whole-word bridge reused",source.includes("(oddPath_iff_actual _ _ _ _).mp (third_nine_prefix_path j k)")&&source.includes("apply canonicalOdd_of_encoding"));
check("explicit index3 is9",source.includes("List.replicate (j+1) 9")&&source.includes(")[3]?).getD 0=9")&&source.includes("  · rfl"));
const allBody=source+readNew("README.md")+readNew("MATHEMATICS.md");
check("no actual196 or deeper-history overclaim",allBody.includes("No fourth/fifth predecessor or actual196 membership is asserted.")&&allBody.includes("The growing-row continuation is a separate obligation."));
const report={
 schema:"p196.third-nine-prefix.repo-survey.source-review.v1",
 status:"PASS_SOURCE_API_REVIEW_UNCOMPILED",
 candidate:{base,source:pin(path.join(base,"BOddGapElevenThirdNinePrefixWitness.lean.txt"),source),audit:pin(path.join(base,"BOddGapElevenThirdNinePrefixWitness.full2.audit.lean.txt"),audit)},
 payloads,reference_bodies:refs,
 checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
 source_literal_arithmetic:{scope:"Only the ten supplied labels and their original terminal condition were checked; no parameter census, transition enumeration, graph or provider proof was executed.",cases:scalar,terminal},
 symbolic_lengths:{basis:["j","k","constant"],F_half:fHalf,G_half:gHalf,gap:M,width,center_index:gHalf,neighbor_index:add(gHalf,[0,0,-1])},
 reused_proof:{name:"nine_suffix",bytes:Buffer.byteLength(suffix),sha256:sha(suffix),git_blob:git(suffix),native_status:"No new execution or acceptance inferred."},
 boundaries:{git_requests:0,native_actions:0,fixtures:0,original_requests:0,ref_changes:0,provider_proof_replay:0,new_census:0}
};
process.stdout.write(JSON.stringify(report,null,2)+"\n");
if(report.failed)process.exitCode=1;
