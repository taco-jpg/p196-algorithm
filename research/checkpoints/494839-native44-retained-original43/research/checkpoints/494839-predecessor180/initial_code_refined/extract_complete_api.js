function extractLeanRecord(s,p,module,name,utf8,sha256){
 const pin=t=>({bytes:utf8(t).length,sha256:sha256(utf8(t))});
 const h=pin(s);if(h.bytes!==p.bytes||h.sha256!==p.sha256)throw Error("source pin "+module);
 const re=new RegExp("^(private )?(def|theorem|abbrev|inductive|structure) "+name+"(?=\\s|\\()","m"),m=re.exec(s);if(!m)throw Error("declaration "+module+"."+name);
 const start=m.index,j=s.indexOf("\n\n",start),end=j<0?s.length:j+1,full=s.slice(start,end);
 let k=full.indexOf(":="),separator=":=";
 if(m[2]==="inductive"||m[2]==="structure"){k=full.indexOf(" where");separator=" where";}
 else {const q=full.indexOf("\n  |");if(q>=0&&(k<0||q<k)){k=q;separator="\n";}}
 if(k<0)throw Error("separator "+name);
 const ns=s.match(/^namespace (\S+)$/m)?.[1];if(!ns)throw Error("namespace "+name);
 const type=full.slice(0,k),body=full.slice(k+separator.length);
 return{name,kind:m[2],private:!!m[1],module,namespace:ns,qualified_name:ns+"."+name,source:p,start_byte:utf8(s.slice(0,start)).length,end_byte:utf8(s.slice(0,end)).length,full,type,separator,body,full_pin:pin(full),type_pin:pin(type),body_pin:pin(body)};
}
