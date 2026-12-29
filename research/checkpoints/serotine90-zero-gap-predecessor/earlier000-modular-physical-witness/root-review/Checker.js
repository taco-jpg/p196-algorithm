function review(input) {
 const source=input.source_body,audit=input.audit_body,checks=[];
 const add=(name,pass,details)=>checks.push({name,pass,details});
 const names=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\s*:/gm)].map(m=>m[1]);
 add("ten_public_zero_input_endpoints",names.length===10,names);
 const headers=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\s*:\s*([\s\S]*?) := by/gm)];
 const audits=[...audit.matchAll(/^example\s*:\s*([\s\S]*?) :=\s*\n\s*([A-Za-z0-9_]+)/gm)];
 const norm=s=>s.replace(/\s+/g,"");
 add("entire_imported_contracts",headers.length===10&&audits.length===10&&headers.every(h=>audits.some(a=>a[2]===h[1]&&norm(a[1])===norm(h[2]))),{headers:headers.length,audits:audits.length});
 const seeds=[1449702034n,5751781475n,11493653050n,16529292461n,32958585022n,55017170945n];
 const next=n=>n+BigInt(n.toString().split("").reverse().join(""));
 add("six_literal_step_equalities",seeds.every((n,i)=>next(n)===(i===5?109924342000n:seeds[i+1])));
 const letters=["S","Q","U","V","R","G"],table=[];
 for(let k=0;k<seeds.length;k++){
  const s=seeds[k].toString(),w=s.length,q=Array.from({length:w},(_,i)=>Number(s[i])+Number(s[w-1-i])),c=[0];
  for(const a of q)c.push(Math.floor((a+c[c.length-1])/10));
  table.push({letter:letters[k],n:String(seeds[k]),width:w,q,carry:c});
 }
 const lists=[...source.matchAll(/List\.ofFn \(fun i : Fin (\d+) => (carry )?q([SQUVRG]) i\.val\) = \[([0-9, ]+)\]/g)];
 add("all_twelve_full_vectors",lists.length===12&&lists.every(m=>{const t=table.find(t=>t.letter===m[3]),v=m[2]?t.carry:t.q,stated=m[4].split(",").map(Number);return v.length===Number(m[1])&&JSON.stringify(v)===JSON.stringify(stated)}),table);
 const forward=(q,c)=>{const L=q.length,g=c[L],digit=q.map((a,i)=>(a+c[i])%10),d=g?digit.concat([g]):digit;return d.map((a,i)=>a+d[d.length-1-i]);};
 add("all_five_full_physical_maps",table.slice(0,5).every((t,i)=>JSON.stringify(forward(t.q,t.carry))===JSON.stringify(table[i+1].q)));
 const residues=[7,5,1,2,4,8],widths=[10,10,11,11,11,11];
 add("mod9_mod11_and_six_age_width_inequalities",seeds.every((n,i)=>Number(n%9n)===residues[i]&&n%11n===0n&&widths[i]===table[i].width&&18+i+11<=4*widths[i]&&2*widths[i]<=18+i+7));
 let residue=196%9;const orbitResidues=[residue];for(let t=0;t<23;t++){residue=2*residue%9;orbitResidues.push(residue);}
 add("actual196_mod9_recurrence",residues.every((r,i)=>r===orbitResidues[18+i]));
 const weak=[57492000n,57521475n,114934050n,165373461n,329747022n,550494945n];
 add("weaker_seed_history",weak.slice(0,-1).every((n,i)=>next(n)===weak[i+1])&&weak[0]%9n===0n&&weak[0]%11n===5n);
 const stripped=source.replace(/\/\*[\s\S]*?\*\//g,"").replace(/--[^\n]*/g,"");
 add("no_placeholders_custom_axioms_or_native_decide",! /\b(sorry|admit|axiom|native_decide)\b/.test(stripped));
 add("foundation_only_import",source.split("\n").filter(l=>/^import /.test(l)).join("\n")==="import P196.Foundations.LychrelDigitSums");
 return {schema:"P196IndependentSourceObservation/v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks,passed:checks.filter(c=>c.pass).length,total:checks.length,native_invocations:0,qualification:"Arithmetic and whole-contract source inspection only; not Lean compilation or orbit196 membership."};
}