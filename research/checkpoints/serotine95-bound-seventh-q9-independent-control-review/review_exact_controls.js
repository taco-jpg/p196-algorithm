"use strict";

/* Independent text-only control reconstruction and full-type checks.
   These functions do not execute Python, Lean, native validators, or payload readers. */

function reviewExactControlDelta(input, pin, extractSpans) {
  const checks = [];
  const add = (id, ok, detail={}) => checks.push({id,status:ok?"PASS":"FAIL",...detail});
  const equal = (a,b) => JSON.stringify(a)===JSON.stringify(b);
  const assertPin = (id, body, expected) => add(id,equal(pin(body),expected),{actual:pin(body),expected});
  const reconstruct = (label, oldBody, newBody, entry, expectedCount) => {
    add(label+".count",entry.patch_count===expectedCount && entry.patches.length===expectedCount,{count:entry.patches.length});
    assertPin(label+".baseline_pin",oldBody,entry.old);
    assertPin(label+".revised_pin",newBody,entry.new);
    let current=oldBody;
    for(let i=0;i<entry.patches.length;i++){
      const p=entry.patches[i],matches=current.slice(p.offset,p.offset+p.old.length)===p.old;
      add(label+".forward_fragment."+String(i+1).padStart(2,"0"),matches,{label:p.label,offset:p.offset});
      if(!matches)break;
      current=current.slice(0,p.offset)+p.new+current.slice(p.offset+p.old.length);
    }
    add(label+".whole_forward",current===newBody);
    current=newBody;
    for(let i=entry.patches.length-1;i>=0;i--){
      const p=entry.patches[i],matches=current.slice(p.offset,p.offset+p.new.length)===p.new;
      add(label+".inverse_fragment."+String(i+1).padStart(2,"0"),matches,{label:p.label,offset:p.offset});
      if(!matches)break;
      current=current.slice(0,p.offset)+p.old+current.slice(p.offset+p.new.length);
    }
    add(label+".whole_inverse",current===oldBody);
  };
  reconstruct("controller",input.oldController,input.newController,input.delta.controller,22);
  reconstruct("workflow",input.oldWorkflow,input.newWorkflow,input.delta.workflow,3);
  const get=(obj,path)=>path.reduce((v,k)=>v===undefined?undefined:v[k],obj);
  const has=(obj,path)=>{let x=obj;for(const k of path){if(x===null||typeof x!=="object"||!Object.hasOwn(x,k))return false;x=x[k];}return true;};
  const mutate=(obj,path,present,value)=>{let x=obj;for(const k of path.slice(0,-1))x=x[k];if(present)x[path.at(-1)]=value;else delete x[path.at(-1)];};
  const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
  for(const entry of input.delta.metadata){
    const base=input.metadata[entry.path].old,actual=input.metadata[entry.path].new,p=entry.literal_patch;
    assertPin(entry.path+".baseline_pin",base,entry.old);
    assertPin(entry.path+".revised_pin",actual,entry.new);
    add(entry.path+".literal_forward",base.slice(p.offset,p.offset+p.old.length)===p.old && base.slice(0,p.offset)+p.new+base.slice(p.offset+p.old.length)===actual);
    add(entry.path+".literal_inverse",actual.slice(p.offset,p.offset+p.new.length)===p.new && actual.slice(0,p.offset)+p.old+actual.slice(p.offset+p.new.length)===base);
    const oldData=JSON.parse(base),newData=JSON.parse(actual),forward=JSON.parse(base),inverse=JSON.parse(actual);
    const fragments=entry.fields.every(f=>has(oldData,f.path)===Object.hasOwn(f,"old") && has(newData,f.path)===Object.hasOwn(f,"new") && equal(get(oldData,f.path),f.old) && equal(get(newData,f.path),f.new));
    add(entry.path+".all_declared_field_values",fragments,{count:entry.fields.length});
    for(const f of entry.fields)mutate(forward,f.path,Object.hasOwn(f,"new"),f.new);
    for(const f of [...entry.fields].reverse())mutate(inverse,f.path,Object.hasOwn(f,"old"),f.old);
    add(entry.path+".complete_field_forward",equal(canonical(forward),canonical(newData)));
    add(entry.path+".complete_field_inverse",equal(canonical(inverse),canonical(oldData)));
  }
  const oldSpans=extractSpans(input.oldController),newSpans=extractSpans(input.newController);
  const changed=Object.keys(oldSpans).filter(k=>oldSpans[k].kind!=="class" && (!newSpans[k] || newSpans[k].body!==oldSpans[k].body)).sort();
  add("functions.exact_changed_set",equal(changed,[...input.delta.changed_existing_functions].sort()),{actual:changed});
  add("functions.exact_added_set",equal(Object.keys(newSpans).filter(k=>!oldSpans[k]).sort(),[...input.delta.new_functions].sort()));
  add("functions.no_removed",Object.keys(oldSpans).every(k=>newSpans[k]));
  for(const k of Object.keys(oldSpans).filter(k=>!changed.includes(k)&&oldSpans[k].kind!=="class")){
    add("function_identity."+k,oldSpans[k].body===newSpans[k].body,{...pin(newSpans[k].body)});
  }
  for(const expected of input.delta.protected_existing_functions){
    add("protected_pin."+expected.name,equal(pin(newSpans[expected.name].body.trimEnd()),{bytes:expected.bytes,sha256:expected.sha256,git_blob:expected.git_blob}));
  }
  return {checks,changed_functions:changed,functions: Object.keys(newSpans).map(k=>({name:k,kind:newSpans[k].kind,unchanged:!!oldSpans[k]&&newSpans[k].body===oldSpans[k].body,...pin(newSpans[k].body)}))};
}

function verifyTargetContract(source,audit,review,target) {
  const need=(ok,message)=>{if(!ok)throw new Error(message);};
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const keyset=(a,b)=>equal(Object.keys(a).sort(),[...b].sort());
  const examples=[...audit.matchAll(/^example(?=\s|\()/gm)];
  need(examples.length===target.endpoints.length,"example count");
  need(equal([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),target.endpoints),"ordered audit axiom commands");
  need(keyset(review.full_public_types,target.endpoints),"review public map");
  need(keyset(review.full_expanded_types,target.endpoints),"review audit map");
  const types=[];
  for(let i=0;i<target.endpoints.length;i++){
    const endpoint=target.endpoints[i],declaration="theorem "+endpoint.split(".").at(-1)+"\n";
    need(source.split(declaration).length-1===1,"unique declaration");
    const start=source.indexOf(declaration)+declaration.length,end=source.indexOf(" := by",start);
    need(end>=start,"source body delimiter");
    const raw=source.slice(start,end),type=raw.trim();
    const example= audit.slice(examples[i].index+examples[i][0].length,i+1<examples.length?examples[i+1].index:audit.length);
    const body=/ :=[ \t]*(?:by[ \t]*\n|\n)/.exec(example);
    need(body!==null,"outer audit body delimiter");
    const expanded=example.slice(0,body.index).trim();
    need(expanded===type,"complete expanded type equals source");
    need(target.public_source_types[endpoint]===declaration+raw,"scope raw public type");
    need(target.expanded_audit_types[endpoint]===expanded,"scope expanded type");
    need(review.full_public_types[endpoint].trim()===type,"review full public type");
    need(review.full_expanded_types[endpoint].trim()===expanded,"review full expanded type");
    types.push({endpoint,raw,canonical:type,expanded,inner_let_assignments:[...type.matchAll(/^\s*let .+ := .+$/gm)].length});
  }
  return types;
}

const metadataCheck = function(oldData,newData,path=[]){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 if(eq(oldData,newData))return [];
 if(oldData && newData && !Array.isArray(oldData)&&!Array.isArray(newData)&&typeof oldData==="object"&&typeof newData==="object"){
  return [...new Set([...Object.keys(oldData),...Object.keys(newData)])].flatMap(k=>metadataCheck(oldData[k],newData[k],[...path,k]));
 }
 return [path];
};
