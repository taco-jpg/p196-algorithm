function makePackedSearchRecords(progress,blockRecords=16384){
 const source=progress||{count:0,blocks:[]},hexDigits=Array.from({length:256},(_,i)=>i.toString(16).padStart(2,"0")),views=[],initialCount=source.count;let count=source.count;
 if(!Number.isInteger(count)||count<0||source.blocks.length!==Math.ceil(count/blockRecords))throw Error("packed count");
 for(let b=0;b<source.blocks.length;b++){const h=source.blocks[b],wanted=Math.min(blockRecords,count-b*blockRecords)*32;if(h.length!==wanted||!/^[0-9a-f]*$/.test(h))throw Error("packed block framing");}
 function view(block){if(!views[block]){const bytes=new Uint8Array(blockRecords*16),h=source.blocks[block]||"";for(let p=0;p<h.length;p+=2)bytes[p/2]=parseInt(h.slice(p,p+2),16);views[block]=new DataView(bytes.buffer);}return views[block];}
 function loc(i){if(!Number.isInteger(i)||i<0||i>=count)throw Error("packed index");return[view(Math.floor(i/blockRecords)),(i%blockRecords)*16];}
 const get32=(i,o)=>{const[v,p]=loc(i);return v.getUint32(p+o,true);},get8=(i,o)=>{const[v,p]=loc(i);return v.getUint8(p+o);};
 function append(vertex,parent,choices,root){const i=count;if(!Number.isInteger(vertex)||vertex<0||vertex>=4294967295||!Number.isInteger(parent)||parent<-1||parent>=i||!Number.isInteger(root)||root<0||root>255)throw Error("packed record bound");
  if(choices.length!==5||choices.some((x,j)=>!Number.isInteger(x)||x<0||x>(j<2?65535:255)))throw Error("packed choice bound");
  const v=view(Math.floor(i/blockRecords)),p=(i%blockRecords)*16;v.setUint32(p,vertex,true);v.setUint32(p+4,parent<0?4294967295:parent,true);v.setUint16(p+8,choices[0],true);v.setUint16(p+10,choices[1],true);v.setUint8(p+12,choices[2]);v.setUint8(p+13,choices[3]);v.setUint8(p+14,choices[4]);v.setUint8(p+15,root);count++;return i;
 }
 function choices(i){const[v,p]=loc(i);return[v.getUint16(p+8,true),v.getUint16(p+10,true),v.getUint8(p+12),v.getUint8(p+13),v.getUint8(p+14)];}
 function exportBlocks(){const out=source.blocks.slice(),first=Math.floor(initialCount/blockRecords);for(let b=first;b<Math.ceil(count/blockRecords);b++){const v=view(b),n=Math.min(blockRecords,count-b*blockRecords)*16,parts=[];let part="";for(let p=0;p<n;p++){part+=hexDigits[v.getUint8(p)];if(part.length===8192){parts.push(part);part="";}}if(part)parts.push(part);out[b]=parts.join("");}return{count,blocks:out};}
 return{get count(){return count;},vertex:i=>get32(i,0),parent:i=>{const p=get32(i,4);return p===4294967295?-1:p;},root:i=>get8(i,15),choices,append,exportBlocks};
}
