"use strict";
return function buildExactSource(R, spec, H) {
  const checks=[], outputs={}, pairs=[];
  const need=(ok,label)=>{checks.push({label,pass:!!ok});if(!ok)throw Error(label);};
  const equal=(a,b)=>a.bytes===b.bytes&&a.git_blob===b.git_blob&&a.sha256===b.sha256;
  const splice=(body,span)=>{
    const bytes=H.utf8(body),old=H.utf8(span.old_text),neo=H.utf8(span.new_text);
    need(span.at>=0&&span.at+old.length<=bytes.length,"span bounded");
    let exact=true;for(let i=0;i<old.length;i++)if(bytes[span.at+i]!==old[i])exact=false;
    need(exact,"span complete exact bytes");
    let at16=0,at8=0;
    while(at8<span.at){const cp=body.codePointAt(at16);at8+=cp<128?1:cp<2048?2:cp<65536?3:4;at16+=cp>65535?2:1;}
    need(at8===span.at&&body.slice(at16,at16+span.old_text.length)===span.old_text,"UTF-8 boundary and literal span");
    const out=body.slice(0,at16)+span.new_text+body.slice(at16+span.old_text.length);
    need(H.utf8(out).length===bytes.length-old.length+neo.length,"exact byte length after splice");
    return out;
  };
  for(const [path, entry] of Object.entries(spec.files)){
    need(!!R[path],"complete before record: "+path);
    const before=R[path].text;
    need(equal(H.pin(before),entry.before),"before whole identity: "+path);
    let body=before;const forward=[];
    for(const change of entry.changes){
      need(typeof change.old_text==="string"&&change.old_text.length>0&&typeof change.new_text==="string","complete literal change");
      const count=body.split(change.old_text).length-1;
      need(count===change.expected_occurrences,"exact occurrence count: "+path);
      let cursor=0;
      for(let k=0;k<count;k++){
        const at16=body.indexOf(change.old_text,cursor);
        need(at16>=0,"literal exists");
        const span={at:H.utf8(body.slice(0,at16)).length,old_text:change.old_text,new_text:change.new_text};
        body=splice(body,span);forward.push(span);cursor=at16+change.new_text.length;
      }
    }
    const inverse=forward.slice().reverse().map(s=>({at:s.at,old_text:s.new_text,new_text:s.old_text}));
    let restored=body;for(const s of inverse)restored=splice(restored,s);
    need(restored===before,"complete inverse literal: "+path);
    outputs[path]={identity:H.pin(body),text:body};
    pairs.push({path,offset_unit:"UTF-8 bytes; sequential evolving whole body",before:{identity:H.pin(before),utf8:before},after:{identity:H.pin(body),utf8:body},forward,inverse});
  }
  return {schema:"p196.current-native-initial-intake.executable-build.v1",outputs,pairs,checks,
    actual_Python:null,actual_authority:null,original_requests:0,ref_mutations:0};
};