function build(I){
 const rows=I.rows;
 const old="theorem checked_rows :\n    frontierRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true := by\n  decide\n";
 if(I.source.split(old).length!==2)throw Error("Expected one original checked_rows declaration");
 const word=x=>"["+x.join(", ")+"]";
 const words=xs=>"["+xs.map(word).join(", ")+"]";
 const privateRows=rows.map((r,i)=>
  "private theorem native_row_"+i+" :\n    prefixPredecessors "+word(r.target)+" = "+words(r.predecessors)+" := by\n  decide\n").join("\n");
 const terms=rows.map(r=>"decide (prefixPredecessors "+word(r.target)+" = "+words(r.predecessors)+")");
 const expression=terms.reduceRight((tail,x)=>"("+x+" && "+tail+")","true");
 const header=old.slice(0,old.lastIndexOf(":= by"));
 const selected=privateRows+"\n"+header+":= by\n  change "+expression+" = true\n  rw ["+rows.map((_,i)=>"native_row_"+i).join(", ")+"]\n";
 const source=I.source.replace(old,selected);
 if(source.replace(selected,old)!==I.source)throw Error("Whole inverse mismatch");
 return {source,audit:I.audit,ledger:{old_fragment:old,new_fragment:selected,
  public_types_changed:0,audit_changed:0,table_changed:0,private_equalities:10,
  native_decide:0,custom_axioms:0,source_inverse_exact:true}};
}