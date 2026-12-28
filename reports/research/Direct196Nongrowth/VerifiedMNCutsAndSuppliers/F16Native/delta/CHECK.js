function check(input) {
 const {H,U}=new Function(input.utility+";return {H,U};")();
 const checks=[];function record(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
 const a=input.original,b=input.selected;
 record("exact original Git",H.textPin(a).git_blob===input.original_pin.git_blob);
 record("exact selected Git",H.textPin(b).git_blob===input.selected_pin.git_blob);
 record("exact unchanged audit Git",H.textPin(input.audit).git_blob===input.audit_pin.git_blob);
 const positions=[...b.matchAll(/decide \+kernel/g)].map(m=>m.index);
 record("134 added kernel selections",positions.length===input.expected_private_rows);
 record("whole literal inverse",b.replace(/decide \+kernel/g,"decide")===a);
 record("exact eight-byte insertion per private row",H.textPin(b).bytes-H.textPin(a).bytes===8*positions.length);
 const decls=[...b.matchAll(/^(private )?theorem ([A-Za-z_][A-Za-z_0-9]*)\b/gm)].map(m=>({private:!!m[1],name:m[2],start:m.index}));
 const hit=[];
 for(const at of positions){
  const d=decls.filter(x=>x.start<at).at(-1);
  if(!d||!d.private||!/^fast_row_\d{3}$/.test(d.name))throw Error("Kernel edit outside numbered private row");
  const next=decls.find(x=>x.start>d.start)?.start??b.length;
  const block=b.slice(d.start,next);
  const proof=block.indexOf(":= by");
  if(proof<0||at<d.start+proof)throw Error("Kernel edit is not in proof");
  hit.push(d.name);
 }
 record("each change is inside a private row proof",hit.length===positions.length);
 record("each private row changed once",new Set(hit).size===input.expected_private_rows);
 const oldRows=[...a.matchAll(/^private theorem (fast_row_\d{3})\b/gm)].map(m=>m[1]);
 record("all original private row names retained",JSON.stringify(hit)===JSON.stringify(oldRows));
 const publics=input.public_names.map(n=>({name:n,original:U.signature(a,n),selected:U.signature(b,n)}));
 record("all eight full public types literal",publics.every(x=>x.original.source_type===x.selected.source_type));
 record("full public arities 0/0/0/0/0/0/0/8",JSON.stringify(publics.map(x=>x.selected.names.length))===JSON.stringify(input.expected_arities));
 record("whole public proof suffix unchanged",a.slice(a.indexOf("\ntheorem checked_fast_rows"))===b.slice(b.indexOf("\ntheorem checked_fast_rows")));
 record("unchanged imports",JSON.stringify(a.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(b.split("\n").filter(x=>x.startsWith("import "))));
 record("no forbidden replacement primitive",!/^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|native_decide)\b/m.test(b));
 return {schema:"verification387-F16-pre-native-literal-delta-report-v1",status:"PASS",checks,checks_passed:checks.length,private_rows:hit,public_arities:publics.map(x=>({name:x.name,arity:x.selected.names.length})),source_changes:"134 exact +kernel insertions, all in private row proofs",audit_changes:0,old_proof_replays:0,native_invocations:0};
}
return check;