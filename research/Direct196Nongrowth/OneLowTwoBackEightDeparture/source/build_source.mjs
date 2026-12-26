export default function build(c) {
  const own=c.module;
  const defMap={...c.definitions,BoundaryRows:c.root_boundary_definition};
  function argsAt(text,pos,count){
    const out=[];let cursor=pos;
    for(let n=0;n<count;n++){
      while(/\s/.test(text[cursor]||""))cursor++;
      const begin=cursor;
      if(text[cursor]==="("){let depth=0;do{if(text[cursor]==="(")depth++;if(text[cursor]===")")depth--;cursor++;if(cursor>text.length)throw Error("unclosed predicate argument");}while(depth);}
      else {const m=text.slice(cursor).match(/^[A-Za-z_][A-Za-z0-9_'.]*|^\d+/);if(!m)throw Error("predicate argument at "+text.slice(cursor,cursor+50));cursor+=m[0].length;}
      out.push(text.slice(begin,cursor));
    }
    return {args:out,end:cursor};
  }
  function expand(text){
    const used=new Set();const names=Object.keys(defMap).sort((a,b)=>b.length-a.length);
    const re=new RegExp("\\b("+names.join("|")+")\\b");
    for(let n=0;n<1000;n++){
      const m=re.exec(text);if(!m)return {text,used:[...used]};
      const d=defMap[m[1]],a=argsAt(text,m.index+m[0].length,d.parameters.length);
      const map=Object.fromEntries(d.parameters.map((p,i)=>[p,a.args[i]]));
      const body=d.body.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,t=>Object.prototype.hasOwnProperty.call(map,t)?map[t]:t);
      text=text.slice(0,m.index)+"("+body+")"+text.slice(a.end);used.add(m[1]);
    }
    throw Error("predicate expansion did not finish");
  }
  let source="import P196.Direct196Nongrowth.OneLowTwoBackBoundary\n\n";
  source+="/-! Exact U8 departure from the one-low/two-back boundary.\nNo native result is asserted by this source artifact. -/\n";
  source+="namespace "+own+"\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\n";
  source+="open P196.Direct196Nongrowth.OneLowTwoBackBoundary\n";
  source+="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
  for(const [name,d] of Object.entries(c.definitions)) source+="def "+name+"\n    "+d.args+" : Prop :=\n  "+d.body+"\n\n";
  for(const raw of c.copied_helper_order.map(n=>c.copied_helpers[n]))source+=raw;
  for(const raw of c.new_private_parts)source+=raw;
  const auditHeader="import "+own+"\n\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen P196.Direct196Nongrowth.OneLowTwoBackBoundary\nopen "+own+"\n\nset_option autoImplicit false\n\n";
  const examples=[],metadata=[];
  for(const ep of c.endpoints){
    source+="theorem "+ep.name+"\n"+ep.args+" :\n"+ep.conclusion+" := by\n"+ep.proof+"\n";
    const full=expand(ep.conclusion);
    const call=own+"."+ep.name+" "+ep.argument_names.join(" ");
    const example="example\n"+ep.args+" :\n"+full.text+" := by\n  simpa only ["+full.used.join(",")+"] using ("+call+")\n";
    examples.push(example);
    metadata.push({name:own+"."+ep.name,argument_count:ep.argument_names.length,arguments:ep.argument_names,
      complete_header:ep.args+" :\n"+ep.conclusion,fully_expanded_conclusion:full.text,unfolded_definitions:full.used,type_example:example});
  }
  source+="end "+own+"\n";
  const audit=auditHeader+examples.join("\n")+"\n"+metadata.map(e=>"#print axioms "+e.name+"\n").join("");
  return {source,audit,audit_header:auditHeader,endpoints:metadata};
};
