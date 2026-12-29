function repair(input,H) {
 const out={};const ledger=[];
 for(const kind of ['source','audit']){
  const old=input[kind],needle=input.edit.old,replacement=input.edit.replacement;
  const at=old.indexOf(needle);
  if(at<0||old.indexOf(needle,at+1)>=0)throw Error('unique edit '+kind);
  const next=old.slice(0,at)+replacement+old.slice(at+needle.length);
  const back=next.slice(0,at)+needle+next.slice(at+replacement.length);
  if(back!==old)throw Error('inverse '+kind);
  const start=kind==='source'?old.indexOf('theorem i_two_prefixes_six_j_parents'):old.indexOf('example');
  const oldProof=old.indexOf(' := by',start),newProof=next.indexOf(' := by',start);
  if(old.slice(oldProof)!==next.slice(newProof))throw Error('proof bytes changed');
  const first=old.indexOf('    (n t : Nat)',start);
  const headerEnd=old.indexOf(')) :',first)+4;
  if(old.slice(first,headerEnd)!==next.slice(first,headerEnd))throw Error('binders changed');
  const h=next.slice(start,newProof);let depth=0;
  for(const c of h){if(c==='(')depth++;if(c===')')depth--;}
  if(depth!==0)throw Error('unbalanced selected header');
  out[kind]=next;
  ledger.push({file:kind,before:H.textPin(old),after:H.textPin(next),replace_char_offset:at,old:needle,replacement,
   inserted_ascii_parentheses:1,byte_delta:H.textPin(next).bytes-H.textPin(old).bytes,
   exact_inverse:true,proof_body_unchanged:true,all_binders_unchanged:true,
   all_other_bytes_unchanged:true,selected_public_header_parenthesis_balance:0});
 }
 return {source:out.source,audit:out.audit,ledger:{schema:'p196-387-I-six-J-public-delimiter-repair-delta-v1',edits:ledger,
  source_mathematical_clauses_changed:false,audit_mathematical_clauses_changed:false,
  qualification:'Only missing case-disjunction closing syntax is supplied; original invalid source/audit preserved.'}};
}
