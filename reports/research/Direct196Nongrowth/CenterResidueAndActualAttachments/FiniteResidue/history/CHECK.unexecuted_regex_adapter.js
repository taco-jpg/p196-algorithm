const {H,U,T}=new Function(input.engine+input.parser+"return {H,U,T};")();
const checks=[];function ck(name,ok){if(!ok)throw Error(name);checks.push(name);}
for(const[k,p]of Object.entries(input.pins)){const got=H.textPin(input.bodies[k]);for(const v of["bytes","sha256","git_blob"])ck("whole "+k+" "+v,got[v]===p[v]);}
const s=input.bodies.source,a=input.bodies.audit,w=input.bodies.witness,f=input.bodies.foundation;
ck("single literal witness import",s.startsWith("import P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness\n"));
ck("no proof escapes",!(/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(s)));
const names=["exact_center_word_residues","center_words_not_late_actual","exact_seeds_not_late_actual"],arities=[0,4,2],types=[];
for(let j=0;j<names.length;j++){
 const t=U.signature(s,names[j]);ck("arity "+names[j],t.names.length===arities[j]);types.push({name:names[j],arguments:t.names.length,full_type:t.source_type});
 const blocks=a.split(/\nexample/).slice(1),stub="theorem audit"+j+blocks[j].split(/\n#print/)[0];
 const at=U.signature(stub.replace(/:=\\s*/,":= by exact "),"audit"+j);ck("complete audit type "+names[j],T.compact(at.source_type)===T.compact(t.source_type));
 ck("complete imported axiom command "+names[j],a.includes("#print axioms P196.Direct196Nongrowth.GroupThreeFiniteCenterResidue."+names[j]));
 ck("complete audit application "+names[j],stub.includes("P196.Direct196Nongrowth.GroupThreeFiniteCenterResidue."+names[j]+(t.names.length?" "+t.names.join(" "):"")));
}
const api={orbit_mod11:U.signature(f,"orbit_mod11_eq_zero_of_six_le").source_type,step_word:U.signature(f,"step_eq_word_value").source_type};
ck("public existing modular theorem",f.includes("\ntheorem orbit_mod11_eq_zero_of_six_le"));
ck("public existing step-word theorem",f.includes("\ntheorem step_eq_word_value"));
ck("correct modular namespace",f.slice(f.lastIndexOf("namespace AstraModular",f.indexOf("theorem orbit_mod11_eq_zero_of_six_le")),f.indexOf("theorem orbit_mod11_eq_zero_of_six_le")).length>0);
ck("next-time threshold",s.includes("196 (k+1) (by decide) (by omega)"));
ck("actual recursive orbit",f.includes("| k + 1 => step (orbit n k)"));
ck("actual column supplier",s.includes("step_eq_word_value (orbit 196 k) d q L hc hrep"));
ck("no digit split assumption",U.signature(s,names[1]).names.join(",")==="k,d,hk,hc");
const arithmetic=[];
for(const [j,expectedSeed,expectedWord]of [[0,1,2],[1,8,5]]){
 const start=w.indexOf("def digitsX"+j+" :"),end=w.indexOf("\ndef qX"+j,start),block=w.slice(start,end),digits=Array(25).fill(null);
 for(const m of block.matchAll(/\|\s*(\d+)\s*=>\s*(\d+)/g)){ck("digit index "+j+" "+m[1],+m[1]<25);digits[+m[1]]=+m[2];}
 ck("all25 literal digits "+j,digits.every(x=>Number.isInteger(x)&&0<=x&&x<=9));
 const seed=BigInt(digits.slice().reverse().join("")),reverse=BigInt(digits.join(""));
 const columns=digits.map((x,i)=>x+digits[24-i]),word=columns.reduce((n,q,i)=>n+BigInt(q)*10n**BigInt(i),0n);
 ck("word equals exact reverse add "+j,word===seed+reverse);
 ck("seed residue "+j,Number(seed%11n)===expectedSeed);
 ck("word residue "+j,Number(word%11n)===expectedWord);
 ck("public folded definition "+j,w.includes("def qX"+j+" : Nat → Nat := columnSum digitsX"+j+" 25"));
 arithmetic.push({name:"qX"+j,seed:String(seed),digits,columns,word_value:String(word),seed_mod11:expectedSeed,word_mod11:expectedWord});
}
return{schema:"p196-finite-center-residue-author-source-data-v1",status:"SOURCE_ONLY_NATIVE_PENDING",checks,passed:checks.length,findings:["Whole3 public endpoints/6 arguments retained by literal audits.","Both full X words have nonzero step-value residues2/5.","Every digit split with either complete foldedword is excluded from orbit196 at k>=5.","Two exact numeric seeds excluded at k>=6.","Existing general mod11 theorem reused, not reproved.","No entiregroup3 or center-family exclusion inferred."],findings_count:6,types,api,arithmetic,pins:input.pins,native:0};
