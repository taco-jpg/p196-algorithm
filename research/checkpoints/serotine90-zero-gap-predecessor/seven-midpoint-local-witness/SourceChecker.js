function checkLocalWitness(input){
const U=Function(input.pool[input.roles.utility].body+";return P196RawDataBytes;")(),D=eval("("+input.pool[input.roles.declaration_parser].body+")"),get=r=>input.pool[input.roles[r]].body,norm=s=>s.replace(/\s+/g,""),checks=[],add=(label,pass)=>checks.push({label,pass:!!pass});
const c=JSON.parse(get("construction")),d=JSON.parse(get("decimal_trace")),inv=JSON.parse(get("inverse")),first=JSON.parse(get("first")),source=get("source"),audit=get("audit"),R=D(source,c.endpoints[0]),O=D(source,c.endpoints[1]);
const ids=Object.entries(input.pool).map(([sha,x])=>{const r=U.rawIdentity(U.utf8Encode(x.body));return{sha,pass:r.computed_git_blob===sha&&r.bytes===x.record.bytes&&r.sha256===x.record.sha256};});add("All thirteen complete input bodies authenticate",ids.length===13&&ids.every(x=>x.pass));
add("Exact selected source and audit",input.roles.source==="29bc64357d0b0e8c63d03b1ea5df9eae4f01b010"&&input.roles.audit==="86a8471fda196232a79bc8a9a7112bc3c4badbd1");
add("First complete source and audit retained",first.source_body===source&&first.audit_body===audit&&first.preparation_edits===0);
add("Only Foundation imported",([...source.matchAll(/^import (.+)$/gm)]).map(m=>m[1]).join("|")==="P196.Direct196Nongrowth.Foundation");
add("Both endpoints closed arity zero",R.args.length===0&&O.args.length===0);
add("Exact rows statement and proof",norm(R.result)===norm(c.rows_type)&&norm(R.proof)===norm(c.rows_proof));
add("Exact orbit statement and proof",norm(O.result)===norm(c.orbit_type)&&norm(O.proof)===norm(c.orbit_proof));
add("Literal data definitions retained",source.includes(c.definitions));
const numericList=/def trace \(k : Nat\) : Nat :=\s*\(\[([0-9,]+)\]/.exec(source)?.[1].split(",");
add("Nine literal integers bind to numeric preparation without reevaluation",JSON.stringify(numericList)===JSON.stringify(d.values)&&d.values.length===9);
add("Lengths retain even initial and original midpoint widths",JSON.stringify(d.widths)==="[30,31,31,31,31,32,32,32,32]");
add("Initial coefficient row binds both17 center cells and6fringe",d.columns[0][0]===10&&d.columns[0][1]===6&&d.columns[0][2]===4&&d.columns[0][14]===17&&d.columns[0][15]===17);
add("Stored numeric-to-coefficient joining observations are reused",d.match_saved_model_stage.length===9&&d.match_saved_model_stage.every(Boolean));
add("All canonical statements explicitly cover the same nine literal rows",norm(R.result).includes("∀k:Fin9,Canonical(tracek)(digitsk)(widthk)")&&norm(R.proof).includes("exacthDigitsk⟨i,hi⟩"));
add("Finite-range column equality retains dependent width",norm(R.result).includes("∀k:Fin9,∀i:Fin(widthk),columnSum(digitsk)(widthk)i=columnski"));
add("Full terminal carry sequence is explicit",source.includes("([1,0,0,0,1,0,0,0,1] : List Nat)"));
add("All-low row7 and high witness in each prior row retained",norm(R.result).includes("∀i:Fin(width7),columns7i≤9")&&norm(R.result).includes("∀k:Fin7,∃i:Fin(widthk),10≤columnski"));
add("Actual literal G and E/V midpoint coordinates retained",["columns40=11","columns41=0","columns42=10","columns514=16","columns515=11","columns516=11","columns614=13","columns615=4","columns616=4"].every(x=>norm(R.result).includes(x)));
add("Finite step relation is separate from orbital induction",norm(O.proof).includes("hStep:∀k:Fin8,step(tracek)=trace(k.val+1):=bydecide")&&norm(O.proof).includes("hOrbit:∀k:Nat,k≤8→orbit(trace0)k=tracek"));
add("Orbit base is trace0 and each successor uses bounded actual step",norm(O.proof).includes("change step(orbit(trace0)k)=trace(k+1)".replace(/\s+/g,""))&&norm(O.proof).includes("exacthStep⟨k,byomega⟩"));
add("First eight literal values nonpalindrome and eighth palindrome",norm(O.result).includes("(∀k:Fin8,¬Palindrome(tracek))∧Palindrome(trace8)"));
add("Explicit non196 qualification is a theorem conjunct",norm(O.result).endsWith("trace0≠196")&&d.seed==="964999999999999800000000000001");
add("Ordinary decide only, no unsafe proof device",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
const examples=[...audit.matchAll(/^example\b/gm)].map((m,i,ms)=>{const b=audit.slice(m.index,ms[i+1]?.index??audit.indexOf("#print",m.index)),cut=b.indexOf(":=");return D("theorem audit_example"+b.slice(7,cut)+" := by\ntrivial\n","audit_example");});
add("Two exact closed imported audit types",examples.length===2&&examples[0].args.length===0&&examples[1].args.length===0&&norm(examples[0].result)===norm(R.result)&&norm(examples[1].result)===norm(O.result));
add("Audit invokes each complete endpoint",norm(audit).includes(":=seven_midpoint_local_rows")&&norm(audit).includes(":=seven_midpoint_local_orbit"));
add("Whole creation dimensions2/2/2/3",inv.pair_count===2&&inv.stage_count===2&&inv.position_count===2&&inv.whole_body_count===3);
for(const p of inv.pairs){const a=inv.pool[p.before.computed_git_blob].body,b=inv.pool[p.after.computed_git_blob].body;add("Exact first creation and inverse "+p.role,a===""&&p.stages.length===1&&p.stages[0].at_utf8===0&&p.stages[0].delete===""&&p.stages[0].insert===b&&p.reverse.length===1&&p.reverse[0].delete===b&&p.reverse[0].insert===""&&b===get(p.role));}
return{schema:"p196-local-midpoint-witness-first-source-observations-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"OBSERVATION_FAILURE_SOURCE_ONLY",first_invocation:true,count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,identities:ids,native_calls:0,model_replays:0,numeric_trace_replays:0};
}
