function Critical378ScalarReview() {
  function insist(p,m) { if(!p) throw Error(m); }
  function poly(tokens,n) {
    let p=0;
    const zero=()=>Array(n+1).fill(0n);
    const add=(a,b)=>a.map((v,i)=>v+b[i]);
    const mul=(a,b)=>{ const av=a.slice(0,n).some(x=>x!==0n), bv=b.slice(0,n).some(x=>x!==0n); insist(!(av&&bv),"Nonlinear expression"); return av?a.map(x=>x*b[n]):b.map(x=>x*a[n]); };
    function atom() {
      const t=tokens[p++];
      if(t==="(") { const r=sum(); insist(tokens[p++]===")","Missing right parenthesis"); return r; }
      const r=zero();
      if(/^s\d+$/.test(t||"")) { const k=Number(t.slice(1)); insist(k<n,"Unknown scalar"); r[k]=1n; return r; }
      insist(/^\d+$/.test(t||""),"Invalid scalar token "+t); r[n]=BigInt(t); return r;
    }
    function product(){let r=atom();while(tokens[p]==="*"){p++;r=mul(r,atom());}return r;}
    function sum(){let r=product();while(tokens[p]==="+"){p++;r=add(r,product());}return r;}
    const r=sum();insist(p===tokens.length,"Trailing expression tokens");return r;
  }
  function expression(raw,n) { const t=raw.match(/s\d+|\d+|[()+*]/g)||[]; insist(t.join("")===raw.replace(/\s/g,""),"Unparsed scalar expression");return poly(t,n); }
  function atoms(raw,n) { if(raw.trim()==="False")return [{op:"false",p:Array(n+1).fill(0n)}]; return raw.split("∧").map(part=>{const m=part.trim().match(/^(.*?)\s*(≤|=|<|≠)\s*(.*?)$/);insist(m,"Unparsed scalar formula "+part);const a=expression(m[1],n),b=expression(m[3],n);return {op:m[2],p:a.map((v,i)=>v-b[i])};}); }
  function pkey(a){return a.op+":"+a.p.map(String).join(",");}
  const evalPoly=(p,x)=>p.reduce((v,c,i)=>v+c*(i<x.length?BigInt(x[i]):1n),0n);
  function holds(a,x){const v=evalPoly(a.p,x);return a.op==="="?v===0n:a.op==="≤"?v<=0n:a.op==="<"?v<0n:a.op==="≠"?v!==0n:false;}
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t;}return a||1n;}
  function primitive(row){let d=0n;for(const x of row)d=gcd(d,x);if(row.every(x=>x===0n))return row;row=row.map(x=>x/d);const first=row.find(x=>x!==0n);return first<0n?row.map(x=>-x):row;}
  function reduceRows(rows,n) {
    const basis=[];
    for(let row of rows.map(primitive)) {
      for(const b of basis) { const a=row[b.pivot]; if(a!==0n)row=primitive(row.map((v,i)=>v*b.row[b.pivot]-a*b.row[i])); }
      const pivot=row.findIndex(x=>x!==0n); if(pivot>=0)basis.push({pivot,row});
      basis.sort((a,b)=>a.pivot-b.pivot);
    }
    return basis;
  }
  function equalConsequence(eq,goal,n) {
    const basis=reduceRows(eq.map(a=>a.p),n);
    if(basis.some(b=>b.pivot===n))return {pass:true,inconsistent:true,basis:basis.map(b=>({pivot:b.pivot,row:b.row.map(String)}))};
    let row=goal.p.slice();
    for(const b of basis){const a=row[b.pivot];if(a!==0n)row=primitive(row.map((v,i)=>v*b.row[b.pivot]-a*b.row[i]));}
    return {pass:row.every(x=>x===0n),inconsistent:false,basis:basis.map(b=>({pivot:b.pivot,row:b.row.map(String)}))};
  }
  function actualToScalar(raw,variables) {
    let s=raw;
    for(const v of [...variables].sort((a,b)=>b.actual.length-a.actual.length)) s=s.split(v.actual).join("§"+v.name+"§");
    return s.replace(/§(s\d+)§/g,"$1");
  }
  function review(t) {
    const n=t.variables.length;
    insist(t.variables.every((v,i)=>v.name==="s"+i),"Scalar variable order");
    const premise=t.premises.flatMap(p=>atoms(p.scalar_type,n)),goals=atoms(t.scalar_goal,n);
    for(const p of t.premises) {
      const actual=atoms(actualToScalar(p.actual_type,t.variables),n),scalar=atoms(p.scalar_type,n);
      insist(JSON.stringify(actual.map(pkey))===JSON.stringify(scalar.map(pkey)),"Premise substitution mismatch "+t.name+"/"+p.actual_name);
    }
    insist(JSON.stringify(atoms(actualToScalar(t.actual_goal,t.variables),n).map(pkey))===JSON.stringify(goals.map(pkey)),"Goal substitution mismatch "+t.name);
    const linear=goals.every(g=>g.op==="="&&equalConsequence(premise.filter(p=>p.op==="="),g,n).pass);
    if(linear)return {name:t.name,mode:"EXACT_INTEGER_LINEAR_EQUALITY_CONSEQUENCE",substitution:true,goals:goals.length,certificates:goals.map(g=>equalConsequence(premise.filter(p=>p.op==="="),g,n))};
    const lower=Array(n).fill(0),upper=Array(n).fill(null);
    for(let iteration=0;iteration<n+2;iteration++) {
      let changed=false;
      for(const a of premise) {
        const variants=a.op==="="? [a.p,a.p.map(x=>-x)]:a.op==="≤"?[a.p]:a.op==="<"?[a.p.map((x,i)=>x+(i===n?1n:0n))]:[];
        for(const r of variants)for(let k=0;k<n;k++)if(r[k]>0n) {
          let rhs=-r[n],known=true;
          for(let j=0;j<n;j++)if(j!==k&&r[j]!==0n) {
            if(r[j]<0n&&upper[j]===null){known=false;break;}
            rhs-=r[j]*BigInt(r[j]>0n?lower[j]:upper[j]);
          }
          if(known&&rhs>=0n){const v=Number(rhs/r[k]);if(upper[k]===null||v<upper[k]){upper[k]=v;changed=true;}}
        }
      }
      if(!changed)break;
    }
    insist(upper.every(x=>Number.isInteger(x)&&x>=0&&x<=40),"Unbounded source arithmetic requires explicit symbolic review "+t.name);
    let candidates=1;for(const u of upper)candidates*=u+1;
    insist(candidates<=30000000,"Focused arithmetic domain too large");
    let tested=0,satisfying=0;const goalRows=new Set();const x=Array(n).fill(0);
    function walk(k) {
      if(k===n){tested++;if(premise.every(a=>holds(a,x))){satisfying++;insist(goals.every(a=>holds(a,x)),"Scalar counterexample "+t.name+":"+JSON.stringify(x));goalRows.add(JSON.stringify(x));}return;}
      for(let v=0;v<=upper[k];v++){x[k]=v;walk(k+1);}
    }
    walk(0);insist(satisfying>0||goals.every(g=>g.op==="false"),"Vacuous transition was not declared an obstruction");
    return {name:t.name,mode:"EXHAUSTIVE_SCALAR_NAT_DOMAIN_DERIVED_FROM_LITERAL_HYPOTHESES",substitution:true,upper_bounds:upper,tested,satisfying,goal_rows:satisfying<=64?[...goalRows].map(JSON.parse):null,qualification:"A bounded source-level arithmetic cross-check, not a Lean compilation or actual-row existence assertion."};
  }
  return {review,atoms,pkey};
}

function Critical378SourceReviewTools(U) {
  const rows=[];
  function check(name,pass,details=null){rows.push({name,pass:!!pass,details});}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function identity(body){const r=U.rawIdentity(U.utf8Encode(body,33554432));return {bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256};}
  function pin(r){return {bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256};}
  function record(label,o){check(label+" full byte identity",typeof o?.body==="string"&&same(identity(o.body),pin(o.record)),o?.record);return o?.body;}
  function unique(text,needle){return text.split(needle).length===2;}
  function declaration(source,name,privateOnly=false){
    const head=(privateOnly?"private theorem ":"theorem ")+name;
    const start=source.indexOf(head);if(start<0)return null;
    const rest=source.slice(start+head.length),next=rest.search(/\n(?:private theorem |theorem |#print |end |\/-)/);
    return source.slice(start,next<0?source.length:start+head.length+next).trimEnd();
  }
  function header(source,name,privateOnly=false){const d=declaration(source,name,privateOnly);return d?d.slice(0,d.indexOf(" := by")).trimEnd():null;}
  function inverse(label,v) {
    record(label+" initial",v.before);record(label+" selected",v.after);
    let current=v.before.body,edits=0;
    for(const [i,s] of v.stages.entries()){
      record(label+" stage"+i+" before",s.before);record(label+" stage"+i+" after",s.after);
      check(label+" stage"+i+" adjacency",current===s.before.body);
      const ordered=s.edits.every((e,j)=>!j||s.edits[j-1].offset_utf16>=e.offset_utf16);
      check(label+" stage"+i+" positioned descending edits",ordered);
      for(const [j,e]of s.edits.entries()){
        check(label+" stage"+i+" edit"+j+" removed bytes",current.slice(e.offset_utf16,e.offset_utf16+e.removed.length)===e.removed);
        current=current.slice(0,e.offset_utf16)+e.inserted+current.slice(e.offset_utf16+e.removed.length);edits++;
      }
      check(label+" stage"+i+" exact forward",current===s.after.body);
      let back=current;
      for(const [j,e]of [...s.edits].reverse().entries()){
        check(label+" stage"+i+" reverse"+j+" inserted bytes",back.slice(e.offset_utf16,e.offset_utf16+e.inserted.length)===e.inserted);
        back=back.slice(0,e.offset_utf16)+e.removed+back.slice(e.offset_utf16+e.inserted.length);
      }
      check(label+" stage"+i+" exact reverse",back===s.before.body);
    }
    check(label+" complete selected body",current===v.after.body);
    return {stages:v.stages.length,positions:edits};
  }
  function firstPacket(q,M){
    for(const k of ["before","pruned","after","audit","foundation","utility"])record("first "+k,q[k]);
    const b=q.before.body,a=q.after.body;
    check("first exact original/source/audit pins",q.before.record.computed_git_blob==="e5731216bd821564a1c704d19e0362e6a25922c5"&&q.after.record.computed_git_blob==="b2ed91291823b22dc8068c14bb5c4e02bb35d2ec"&&q.audit.record.computed_git_blob==="6b2ed1b2d33c7bc79eb0ec06e1021a803f1b80b0");
    const optionLines=s=>s.split("\n").filter(x=>/^(import |open |set_option |namespace |end |#print axioms )/.test(x));
    check("first import/options/namespaces/queries literal",same(optionLines(b),optionLines(a)));
    check("first exactly seventeen scalar descriptors",q.scalar_transitions.length===17);
    const originals=[...b.matchAll(/^private theorem (\S+)/gm)].map(x=>x[1]);
    check("first original seven generic helpers",originals.length===7);
    for(const name of originals)check("first literal helper "+name,declaration(b,name,true)===declaration(a,name,true));
    check("first two public declarations",same([...a.matchAll(/^theorem (\S+)/gm)].map(x=>x[1]),["nongrowing_predecessor_prefix","growing_predecessor_prefix"]));
    const typeRows=q.types.full_statements;
    check("first complete full6+6 argument arities",same(typeRows.map(r=>r.explicit_arguments),[6,6]));
    for(const t of typeRows){
      const name=t.endpoint.split(".").pop();
      check("first exact complete header "+name,header(b,name)===t.public_header&&header(a,name)===t.public_header);
      check("first unchanged complete imported example "+name,unique(q.audit.body,t.full_block));
      check("first full six-argument application "+name,t.argument_names.length===6&&t.full_call.endsWith(" "+t.argument_names.join(" ")));
      const body=declaration(a,name);
      check("first public recursive-carry arithmetic is not passed to omega "+name,!/\bomega\b/.test(body));
      check("first six explicit finite width witnesses "+name,[0,1,2,3,4,5].every(i=>body.includes("(by decide : "+i+" < 6) hL")));
      check("first clears all superseded list hypotheses "+name,["hp","hp1","hp2","hp3","hp4","hp5"].every(x=>body.includes("clear "+x+"\n")));
    }
    const math=[];
    for(const t of q.scalar_transitions){
      check("first exact scalar lemma "+t.name,unique(a,t.lemma_body));
      check("first exact scalar application "+t.name,unique(a,t.application));
      check("first scalar-only arithmetic "+t.name,!/\b(?:carry|backCarry|backOutput|nextColumns|Admissible|q|L)\b/.test(t.lemma_body)&&t.lemma_body.endsWith("  omega\n"));
      const expected="exact "+t.name+" "+t.variables.map(v=>"("+v.actual+")").join(" ")+" "+t.premises.map(p=>p.actual_name).join(" ");
      check("first all literal scalar actual arguments "+t.name,t.application.replace(/\s+/g," ").trim()===expected);
      let r;try{r=M.review(t);check("first exact scalar arithmetic "+t.name,true,{mode:r.mode,tested:r.tested??null,satisfying:r.satisfying??null});}catch(e){r={name:t.name,error:String(e)};check("first exact scalar arithmetic "+t.name,false,r);} math.push(r);
    }
    check("first no proof escapes",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(a.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms .*$/gm,"")));
    const iv=inverse("first full original-to-selected inverse",q.inverse);
    check("first full inverse counts",iv.stages===5&&iv.positions===85);
    return {math,inverse:iv,original_helpers:originals};
  }
  return {rows,check,same,identity,pin,record,unique,declaration,header,inverse,firstPacket};
}
function verifyCritical378FirstScalarIndependentSource(input,U) {
  const M=Critical378ScalarReview(), S=Critical378SourceReviewTools(U);
  const details=S.firstPacket(input,M);
  const failed=S.rows.filter(r=>!r.pass);
  return {
    schema:"p196-critical378-first-scalar-independent-source-checks-v1",
    status:failed.length?"FAILED_SOURCE_CHECKS":"PASS_SOURCE_ONLY_NATIVE_UNVERIFIED",
    selected_source:input.after.record, unchanged_audit:input.audit.record,
    checks:S.rows.length, failed_count:failed.length, rows:S.rows, details,
    operations:{source_author_gate_invocations:0,Lean_compilations:0,native_processes:0,provider_original_requests:0,actual_or_synthetic_execution_receipts:0},
    qualification:"Independent source identities, full public types, reversible bytes, exact scalar substitution and arithmetic only. The bounded scalar valuations are not native process fixtures or actual orbit witnesses."
  };
}
