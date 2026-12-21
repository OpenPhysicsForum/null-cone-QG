  const proofBase='https://github.com/OpenPhysicsForum/null-cone-QG/blob/main/docs/';
  for(const row of c.rows||[]){
   if(row.source===src||!row.source.startsWith(proofBase))continue;
   const label=row.doc.endsWith('.md')?row.doc.split('/').slice(-2,-1)[0]+' · '+number(c.id):sourceLabel(row.source);
   meta.append(' · ',ymHref(label,row.source));
  }
  const scope=D.states[+slider.value-first].reviews?.[c.id];
  if(scope)box.append(el('p',scope));
