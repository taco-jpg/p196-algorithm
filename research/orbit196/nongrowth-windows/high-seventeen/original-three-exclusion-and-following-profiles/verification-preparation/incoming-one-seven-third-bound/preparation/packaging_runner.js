const f=new Function(checker+"return checkIncomingThirdPreparation;")();
return JSON.stringify(f(JSON.parse(input)),null,2)+"\n";
