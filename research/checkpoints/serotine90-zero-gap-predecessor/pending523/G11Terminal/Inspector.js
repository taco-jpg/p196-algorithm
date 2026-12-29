function checkG11Terminal(input){
 const f=Object.fromEntries(input.files.map(x=>[x.role,x.body])),norm=s=>s.replace(/\s+/g," ").trim();
 const checks=[],add=(name,ok,detail)=>checks.push({name,ok:!!ok,detail});
 function header(s,name){const m=new RegExp("^theorem "+name+"\\b","m").exec(s);if(!m)throw Error(name);const p=m.index+m[0].length,e=/ := by\n/.exec(s.slice(p));if(!e)throw Error("proof "+name);return s.slice(p,p+e.index);}
 function auditHeaders(s){return [...s.matchAll(/^example\b/gm)].map(m=>{const p=m.index+7,e=/ :=(?: by)?\n/.exec(s.slice(p));if(!e)throw Error("auditproof");return s.slice(p,p+e.index);});}
 function split(h){let depth=0,begin=-1;const binders=[];for(let i=0;i<h.length;i++){if(h[i]==="("){if(depth===0)begin=i;depth++;}else if(h[i]===")"){depth--;if(depth===0){const g=h.slice(begin+1,i);binders.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));}}else if(h[i]===":"&&depth===0)return {params:h.slice(0,i).trim(),result:h.slice(i+1).trim(),binders};}throw Error("noresult");}
 const rawNames=["growing_eleven_fifth_ne_eight","physical_terminal_eleven_low_fifth"];
 const rawHeads=rawNames.map(n=>header(f.raw,n)),actualName="actual196000_terminal100_eleven_terminal_fifth",act=header(f.actual,actualName);
 const ra=auditHeaders(f.raw_audit),aa=auditHeaders(f.actual_audit);
 add("Exact public endpoint and audit counts",rawHeads.length===2&&ra.length===3&&aa.length===2,null);
 rawHeads.forEach((h,i)=>{add("Complete named raw header "+rawNames[i],norm(h)===norm(ra[i]),null);add("Complete raw binder count "+rawNames[i],split(h).binders.length===[7,10][i],split(h).binders);});
 add("Complete named actual full22 header",norm(act)===norm(aa[0]),null);
 add("Actual binder count22",split(act).binders.length===22,split(act).binders);
 const old=split(header(f.old_actual,"actual196000_terminal100_ten_eleven_growing_ancestor"));
 const terminal=split(header(f.terminal_actual,"actual196000_terminal100_fourth_low"));
 const current=split(act);
 add("Exactly original21 plus existing explicit hD3",norm(current.params)===norm(old.params+"\n(hD3 : columnSum d Z 3 ≤ 9)"),null);
 add("Same original22 header as terminal-low provider",norm(current.params)===norm(terminal.params),null);
 add("Entire named B/S ancestor parent literal",current.result.startsWith("("+old.result+") ∧"),{characters:old.result.length});
 add("Entire named terminal-low parent literal",current.result.includes("("+terminal.result+") ∧"),{characters:terminal.result.length});
 const oldEx=split(auditHeaders(f.old_actual_audit)[1]).result,termEx=split(auditHeaders(f.terminal_audit)[0]).result,expanded=split(aa[1]).result;
 add("Entire expanded B/S parent literal",expanded.startsWith("("+oldEx+") ∧"),{characters:oldEx.length});
 add("Entire expanded terminal parent literal",expanded.includes("("+termEx+") ∧"),{characters:termEx.length});
 const ports="(d 2 = 0 ∧ carry (nextColumns g N) (N - 3) = 0 ∧ d 3 = 8 + carry (nextColumns (nextColumns g N) (N + 1)) (N - 3) ∧ g 4 ≠ 8)";
 add("Complete raw expanded ports exact",norm(ra[2])===norm(rawHeads[1].replace("ElevenTerminalPorts g d N",ports)),null);
 const actPorts="(columnSum d Z 2 = 0 ∧ carry (nextColumns (columnSum g W) W) (W - 3) = 0 ∧ columnSum d Z 3 = 8 + carry (nextColumns (nextColumns (columnSum g W) W) (W + 1)) (W - 3) ∧ columnSum g W 4 ≠ 8)";
 add("Expanded actual result exact composition",norm(expanded)===norm("("+oldEx+") ∧ ("+termEx+") ∧ (columnSum g W 3 = 11 → "+actPorts+")"),null);
 add("Expanded actual original22 header exact",norm(split(aa[1]).params)===norm(current.params),null);
 add("Original terminal map retained in physical result",split(rawHeads[1]).result.includes("(terminalFourthValues (g 3) (carry g (N - 4))"),null);
 const trunc=(a,b)=>a>b?a-b:0n;
 function tv(g,x,y,z){const h=(g+x)/10n,e=trunc(trunc(g+10n,9n*h),10n*((g+1n)/10n)),p=(e+y)/10n,e2=trunc(9n,9n*h),p2=(e2+p)/10n,b2=trunc(2n*e2+p,10n*p2),b=trunc(2n*e+y,10n*(e/10n+p)),q=(b+z)/10n,q2=(b2+q)/10n,d2=trunc(2n*b2+q,10n*(b2/10n+q2)),d=trunc(2n*b+b2/10n+z,10n*((b+b2/10n)/10n+q));return [Number(d2),Number(d)];}
 const values=[];for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){const value=tv(11n,BigInt(x),BigInt(y),BigInt(z));values.push({x,y,z,value,expected:[0,8+2*y+z],low:value[1]<=9});}
 add("Eight new exact G11 scalar evaluations",values.every(v=>JSON.stringify(v.value)===JSON.stringify(v.expected)),values);
 add("Low D3 selects exact y0 and D3=8+z",values.every(v=>v.low===(v.y===0)&&(!v.low||v.value[0]===0&&v.value[1]===8+v.z)),null);
 const obstruction=[];for(let c3=0;c3<=1;c3++)for(let back5=0;back5<=1;back5++){const low4=Math.floor((11+c3)/10),back4=Math.floor((8+back5)/10),output4=(8+low4)%10+(11+back4)%10;obstruction.push({c3,back5,low4,back4,output4});}
 add("New G4=8 obstruction local arithmetic",obstruction.every(v=>v.low4===1&&v.back4===0&&v.output4===10),obstruction);
 add("Same canonical parent calls and literal whole retention",f.actual.includes("have hOld := actual196000_terminal100_ten_eleven_growing_ancestor")&&f.actual.includes("have hFourth := actual196000_terminal100_fourth_low")&&f.actual.includes("refine ⟨hOld, hFourth, ?_⟩"),null);
 add("Existing terminal map consumed directly",f.actual.includes(":= hFourth.2.1.2")&&f.actual.includes("hW5 hcG hFlags.1 hEleven hPair hD3"),null);
 add("Width recovered from original supplied history",f.actual.includes("have hWL : W = L := hParents.1.1")&&f.actual.includes("have hL5 : 5 ≤ L := hPrevious.1.2.1"),null);
 add("No public solver invocation",rawNames.every((n,i)=>{const start=f.raw.indexOf("theorem "+n),end=i+1<rawNames.length?f.raw.indexOf("theorem "+rawNames[i+1]):f.raw.indexOf("#print");return !/\bomega\b/.test(f.raw.slice(start,end));})&&!/\bomega\b/.test(f.actual.slice(f.actual.indexOf("theorem "+actualName))),null);
 add("No proof placeholders or new axioms",!/\b(sorry|admit|unsafe|native_decide)\b|^\s*axiom\s/m.test(f.raw+"\n"+f.actual+"\n"+f.raw_audit+"\n"+f.actual_audit),null);
 add("Only actual hD3 extra input; no hD4 or palindrome input",!/\(hD4\b|\(hpal\b/.test(current.params),null);
 add("Exact new predicate four clauses",f.raw.includes("d 2 = 0 ∧ carry e (N - 3) = 0 ∧\n  d 3 = 8 + carry b (N - 3) ∧ g 4 ≠ 8"),null);
 add("Typed e zero-carry alias selection",f.raw.includes("have hEZero : carry e (N - 3) = 0 := hZero")&&f.raw.includes("simpa only [hEZero, hE4] using hEBack"),null);
 add("Foundation APIs read and bound",input.foundation_source==="8a865176625283648a8a20dd2411ed77670eb0a2"&&["folded_emission_overflow","folded_delay_update","folded_carry_transition","carry_bounded","admissible_next"].every(n=>!!input.foundation_api[n]),null);
 add("Accepted scalar and terminal source identity bindings",input.files.find(x=>x.role==="scalar").identity.git_blob==="55e290350fef55af166dbd847b9ae476cf0de343"&&input.files.find(x=>x.role==="terminal_actual").identity.git_blob==="0ec33cc32ec20456963d033c62c07ccef0ff5520",null);
 return {schema:"p196-g11-terminal-author-first-v1",checks,passed:checks.filter(x=>x.ok).length,total:checks.length,new_closed_values:values,obstruction_local_values:obstruction,native_calls:0,lean_parser_calls:0,accepted_provider_rebuilds:0,accepted_provider_replays:0};
}
