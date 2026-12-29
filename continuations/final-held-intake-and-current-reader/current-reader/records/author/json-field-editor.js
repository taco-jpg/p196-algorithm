return function(H) {
  function locations(raw) {
    let p=0; const rows={};
    const ws=()=>{while(/\s/.test(raw[p]||"")&&p<raw.length)p++};
    function string(){const a=p++;while(p<raw.length){const c=raw[p++];if(c==="\\")p++;else if(c==='"')return raw.slice(a,p)}throw Error("unterminated JSON string")}
    function walk(path){ws();const start=p,c=raw[p];
      if(c==="{"){p++;ws();if(raw[p]!=="}"){while(true){ws();const k=JSON.parse(string());ws();if(raw[p++]!==":")throw Error("JSON colon");walk(path+"/"+k.replace(/~/g,"~0").replace(/\//g,"~1"));ws();if(raw[p]==="}")break;if(raw[p++]!==",")throw Error("JSON object comma")}}p++}
      else if(c==="["){p++;ws();let i=0;if(raw[p]!=="]"){while(true){walk(path+"/"+i++);ws();if(raw[p]==="]")break;if(raw[p++]!==",")throw Error("JSON array comma")}}p++}
      else if(c==='"')string();else{while(p<raw.length&&!/[\s,}\]]/.test(raw[p]))p++}
      rows[path]={start,end:p};
    }
    walk("");ws();if(p!==raw.length)throw Error("trailing JSON");return rows;
  }
  function editor(before,path){let raw=before.raw;const spans=[];
    function replace(old,neu,offset){if(offset===undefined){offset=raw.indexOf(old);if(offset<0||raw.indexOf(old,offset+1)>=0)throw Error("nonunique literal")}if(raw.slice(offset,offset+old.length)!==old)throw Error("edit preimage");spans.push({offset_utf16:offset,old,new:neu});raw=raw.slice(0,offset)+neu+raw.slice(offset+old.length)}
    function set(pointer,value){const at=locations(raw)[pointer];if(!at)throw Error("missing pointer "+pointer);const depth=pointer.split("/").length-1;const neu=JSON.stringify(value,null,2).replace(/\n/g,"\n"+"  ".repeat(depth));replace(raw.slice(at.start,at.end),neu,at.start)}
    function append(key,value){if(Object.hasOwn(JSON.parse(raw),key))throw Error("existing key "+key);const end=raw.lastIndexOf("\n}");if(end<0)throw Error("root closing");const neu=",\n  "+JSON.stringify(key)+": "+JSON.stringify(value,null,2).replace(/\n/g,"\n  ");replace("",neu,end)}
    function result(){JSON.parse(raw);return {path,before,after:{raw,identity:H.pin(raw)},coordinate:"sequential UTF16 spans; whole UTF8 identities",spans}}
    return {set,append,replace,result};
  }
  return {locations,editor};
};