// Motor de montajes. Unidad = distancia entre dos agujeros. T = grosor de una tabla.
(function(g){
const T=.17,R=.125,H=.34; // grosor, radio del tornillo, medio lado del taco
const KINDS={ // caja completa: 46 piezas
 moon:{n:2,es:'Media luna azul',pl:'Medias lunas azules'},red:{n:4,es:'Tabla roja de 3 agujeros',pl:'Tablas rojas de 3 agujeros'},b3:{n:1,es:'Taco de 3 agujeros',pl:'Tacos de 3 agujeros'},
 yel:{n:4,es:'Tabla amarilla de 2 agujeros',pl:'Tablas amarillas de 2 agujeros'},b2:{n:1,es:'Taco de 2 agujeros',pl:'Tacos de 2 agujeros'},cube:{n:2,es:'Cubo',pl:'Cubos'},
 thin:{n:4,es:'Disco fino',pl:'Discos finos'},thick:{n:4,es:'Disco grueso',pl:'Discos gruesos'},wheel:{n:4,es:'Rueda',pl:'Ruedas'},
 L:{n:4,es:'Tornillo largo',pl:'Tornillos largos'},M:{n:4,es:'Tornillo mediano',pl:'Tornillos medianos'},S:{n:4,es:'Tornillo corto',pl:'Tornillos cortos'},nut:{n:6,es:'Tuerca',pl:'Tuercas'}};
const LEN={L:1.4,M:.85,S:.5},NUT=.25;
const TH={moon:1,red:1,yel:1,thin:1,thick:2,wheel:2,b3:4,b2:4,cube:4};
const HOLES={moon:[[-1,0],[0,0],[1,0],[0,.72]],red:[[-1,0],[0,0],[1,0]],b3:[[-1,0],[0,0],[1,0]],yel:[[-.5,0],[.5,0]],b2:[[-.5,0],[.5,0]],cube:[[0,0]],thin:[[0,0]],thick:[[0,0]],wheel:[]};
const HL={red:1.31,b3:1.31,yel:.775,b2:.775,cube:H},HW={red:.32,yel:.32,b3:H,b2:H,cube:H};
const add=(a,b,k=1)=>[a[0]+b[0]*k,a[1]+b[1]*k,a[2]+b[2]*k],sub=(a,b)=>add(a,b,-1),dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2],
 cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],len=a=>Math.hypot(...a);
function outline(k){
 if(k==='moon'){const p=[];for(let i=0;i<=12;i++){const a=Math.PI*i/12;p.push([1.31*Math.cos(a),-.31+1.31*Math.sin(a)])}return p}
 if(HL[k])return[[HL[k],-HW[k]],[HL[k],HW[k]],[-HL[k],HW[k]],[-HL[k],-HW[k]]];
 const r=k==='wheel'?.63:.31,p=[];for(let i=0;i<16;i++)p.push([r*Math.cos(i*Math.PI/8),r*Math.sin(i*Math.PI/8)]);return p}
const OUT={};for(const k in TH)OUT[k]=outline(k);
// u = eje largo, n = eje del grosor, v = n x u
class Build{
 constructor(){this.parts=[];this.bolts=[]}
 put(k,p,u,n){const o={k,p,u,n,v:cross(n,u)};this.parts.push(o);return o}
 // apila piezas desde el punto o hacia fuera; el tornillo entra desde fuera. Un numero = grosores ya colocados.
 stack(o,dir,items,bolt,opt={}){
  let s=0;const d=dir,ax=Math.abs(d[2])>.5?2:Math.abs(d[1])>.5?1:0;
  for(const it of items){
   if(typeof it==='number'){s+=it*T;continue}
   const [k,h=0,ang=0]=it,a=ang*Math.PI/180,c=Math.cos(a),q=Math.sin(a),th=TH[k]*T;
   const n=[[1,0,0],[0,1,0],[0,0,1]][ax],u=[[0,c,q],[c,0,q],[c,q,0]][ax],v=cross(n,u),hh=k==='wheel'?[0,0]:HOLES[k][h];
   let p=add(o,d,s+th/2);p=add(add(p,u,-hh[0]),v,-hh[1]);
   if(k==='wheel')this.put('thick',p,u,n);
   this.put(k,p,u,n);s+=th}
  if(bolt){const gap=opt.free!=null?LEN[bolt]-opt.free:s;this.bolts.push({k:bolt,p:add(o,d,gap),d:d.map(x=>-x),nut:!!opt.nut,free:opt.free!=null})}
  return this}
 // simetrico a los dos lados de un taco de centro z=0
 sides(x,y,items,bolt,z=H,opt){for(const s of[1,-1])this.stack([x,y,s*z],[0,0,s],typeof items==='function'?items(s):items,bolt,opt);return this}
}
function prism(c,u,v,n,out,h){const pts=[];for(const s of[-h,h])for(const[a,b]of out)pts.push(add(add(add(c,u,a),v,b),n,s));
 const e=[n];for(let i=0;i<out.length;i++){const j=(i+1)%out.length,a=out[j][0]-out[i][0],b=out[j][1]-out[i][1],l=Math.hypot(a,b);e.push(add(u.map(x=>x*a/l),v,b/l))}
 const f=[n,...e.slice(1).map(x=>cross(x,n))];
 const lo=[9,9,9],hi=[-9,-9,-9];for(const p of pts)for(let i=0;i<3;i++){lo[i]=Math.min(lo[i],p[i]);hi[i]=Math.max(hi[i],p[i])}
 return{pts,e,f,lo,hi}}
const EPS=.016;
function hit(A,B){for(let i=0;i<3;i++)if(A.hi[i]-B.lo[i]<EPS||B.hi[i]-A.lo[i]<EPS)return false;
 const t=a=>{const l=len(a);if(l<1e-4)return false;let a0=99,a1=-99,b0=99,b1=-99;for(const p of A.pts){const d=dot(p,a)/l;if(d<a0)a0=d;if(d>a1)a1=d}for(const p of B.pts){const d=dot(p,a)/l;if(d<b0)b0=d;if(d>b1)b1=d}return a1-b0<EPS||b1-a0<EPS};
 for(const a of A.f)if(t(a))return false;for(const a of B.f)if(t(a))return false;
 if(Math.abs(dot(A.f[0],B.f[0]))<.99)for(const a of A.e)for(const b of B.e)if(t(cross(a,b)))return false;
 return true}
const perp=d=>{const u=Math.abs(d[0])<.9?[1,0,0]:[0,1,0];let a=cross(d,u);const l=len(a);a=a.map(x=>x/l);return[a,cross(d,a)]};
const circ=(r,n=12)=>[...Array(n)].map((_,i)=>[r*Math.cos(i*2*Math.PI/n),r*Math.sin(i*2*Math.PI/n)]);
const C40=circ(.4),C25=circ(.25),CS=circ(.118,8);
function segDist(a,b,c,d){ // distancia minima entre segmentos (muestreo fino, suficiente aqui)
 let m=9;for(let i=0;i<=16;i++){const p=add(a,sub(b,a),i/16),w=sub(d,c),t=Math.max(0,Math.min(1,dot(sub(p,c),w)/dot(w,w)));m=Math.min(m,len(sub(p,add(c,w,t))))}return m}
function check(b,opt={}){
 const err=m=>({ok:false,why:m}),P=b.parts,cnt={};
 for(const p of P)cnt[p.k]=(cnt[p.k]||0)+1;for(const s of b.bolts){cnt[s.k]=(cnt[s.k]||0)+1;if(s.nut)cnt.nut=(cnt.nut||0)+1}
 for(const k in cnt)if(cnt[k]>KINDS[k].n)return err('faltan '+k);
 b.count=cnt;
 const V=P.map(p=>prism(p.p,p.u,p.v,p.n,OUT[p.k],TH[p.k]*T/2));
 const adj=P.map(()=>[]);
 for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){
  if((P[i].k==='thick'&&P[j].k==='wheel')&&len(sub(P[i].p,P[j].p))<.01){adj[i].push(j);adj[j].push(i);continue}
  if(hit(V[i],V[j]))return err('choque '+P[i].k+'-'+P[j].k)}
 const caps=[];
 for(const s of b.bolts){
  const L=LEN[s.k],st=[];
  P.forEach((p,i)=>{if(p.k==='wheel')return;
   const ax=[[p.n,TH[p.k]*T/2,HOLES[p.k].map(h=>add(add(p.p,p.u,h[0]),p.v,h[1]))]];
   if(TH[p.k]===4){ax.push([p.v,H,HOLES[p.k].map(h=>add(p.p,p.u,h[0]))]);ax.push([p.u,HL[p.k],[p.p]])}
   for(const[n,h,cs]of ax)if(Math.abs(dot(n,s.d))>.999)for(const c of cs){const w=sub(c,s.p),z=dot(w,s.d);if(len(add(w,s.d,-z))<.02&&z+h>.01&&z-h<L-.01)return void st.push({i,a:z-h,b:z+h,thr:TH[p.k]===4})}});
  st.sort((a,b)=>a.a-b.a);if(!st.length)return err('tornillo suelto');
  let e=s.free?st[0].a:0;for(const q of st){if(Math.abs(q.a-e)>.02)return err('hueco en el tornillo');e=q.b}
  const last=st[st.length-1];
  if(s.nut){if(e<L-NUT-.005||e>L-.09)return err('largo con tuerca '+s.k+' '+(e/T).toFixed(1))}
  else{if(!last.thr)return err('sin rosca');if(L-last.a<.14)return err('agarra poco');if(L-e>.05)return err('sobresale')}
  if(st.length<2&&!s.free)return err('no une nada');
  for(let q=1;q<st.length;q++){adj[st[q].i].push(st[q-1].i);adj[st[q-1].i].push(st[q].i)}
  s.st=st.map(q=>q.i);s.end=e;s.a=s.p;s.b=add(s.p,s.d,L-R);
  const[x,y]=perp(s.d),sh=prism(add(s.p,s.d,L/2),x,y,s.d,CS,L/2);
  for(let i=0;i<P.length;i++)if(!s.st.includes(i)&&!(P[i].k==='wheel'&&s.st.some(j=>adj[j].includes(i)))&&hit(sh,V[i]))return err('tornillo contra '+P[i].k);
  const cap=(o,d)=>{caps.push(prism(add(o,d,.03),x,y,d,C40,.03));caps.push(prism(add(o,d,.15),x,y,d,C25,.09))};
  const inv=s.d.map(q=>-q);cap(s.p,inv);if(s.nut)cap(add(s.p,s.d,e),s.d);
 }
 for(let i=0;i<b.bolts.length;i++)for(let j=i+1;j<b.bolts.length;j++)if(segDist(b.bolts[i].a,b.bolts[i].b,b.bolts[j].a,b.bolts[j].b)<.24)return err('tornillos cruzados');
 for(let i=0;i<caps.length;i++){for(const v of V)if(hit(caps[i],v))return err('cabeza contra pieza');for(let j=i+1;j<caps.length;j++)if((i>>1)!==(j>>1)&&hit(caps[i],caps[j]))return err('cabezas')}
 const seen=new Set([0]),q=[0];while(q.length)for(const j of adj[q.pop()])if(!seen.has(j)){seen.add(j);q.push(j)}
 if(seen.size<P.length)return err('piezas sueltas');
 // equilibrio: centro de masas sobre la base de apoyo
 let y0=9,m=0,c=[0,0,0];for(const v of[...V,...caps])y0=Math.min(y0,v.lo[1]);
 P.forEach(p=>{const w=TH[p.k]*{moon:2.7,red:1.68,yel:1,thin:.3,thick:.3,wheel:.6,b3:1.7,b2:1,cube:.46}[p.k];m+=w;c=add(c,p.p,w)});c=c.map(x=>x/m);
 const g=[];for(const v of[...V,...caps])for(const p of v.pts)if(p[1]<y0+.035)g.push([p[0],p[2]]);
 let inside=true;for(let a=0;a<48&&inside;a++){const dx=Math.cos(a*Math.PI/24),dz=Math.sin(a*Math.PI/24);inside=Math.max(...g.map(p=>p[0]*dx+p[1]*dz))>c[0]*dx+c[2]*dz+.04}
 b.stable=inside;b.y0=y0;if(!inside&&!opt.tip)return err('se cae');
 if(cnt.wheel&&opt.roll){for(let i=0;i<P.length;i++)if(P[i].k!=='wheel'&&V[i].lo[1]<y0+.02)return err('roza el suelo')}
 b.V=V;return{ok:true}}

// ---------- Familias de montajes ----------
const X=[1,0,0],Y=[0,1,0],Z=[0,0,1],nX=[-1,0,0],nY=[0,-1,0],nZ=[0,0,-1];
const F=[];const fam=(id,cat,opts,make,o={})=>F.push({id,cat,opts,make,...o});
const pan=(k,a=0)=>[k,1,a];
fam('coche','ruedas',{capas:['rar','ara','rrr','aar','arr','rra'],extra:['','mastil','aleron','alerongrande','diagonal','cresta']},(b,o)=>{
 const l=[...o.capas].map(c=>c==='r'?['red',2]:['moon',2]);
 b.stack([1,0,-3.5*T],Z,[['wheel'],...l,['wheel']],'L',{nut:1}).stack([-1,0,-3.5*T],Z,[['wheel'],3,['wheel']],'L',{nut:1});
 const m=[...o.capas].map((c,i)=>c==='a'?i:-1).filter(i=>i>=0);
 if(o.extra){if(!m.length)return null;const it={mastil:['yel',0,90],aleron:['yel',0,180],alerongrande:['red',1,0],diagonal:['yel',0,135],cresta:['red',0,90]}[o.extra];
  if(m.length===1)b.stack([0,.72,(m[0]-1.5)*T],Z,[1,it],'S',{nut:1});
  else if(m[1]-m[0]===2)b.stack([0,.72,-1.5*T],Z,[1,it,1,['thin']],'M',{nut:1});
  else b.stack([0,.72,(m[0]-1.5)*T],Z,[2,it,['thin']],'M',{nut:1})}
 return({'':o.capas==='rrr'?'Coche plano':'Escarabajo',mastil:'Coche con antena',aleron:'Coche con alerón',alerongrande:'Coche de carreras',diagonal:'Coche con palanca',cresta:'Coche con mástil'})[o.extra]},{roll:1});
const chassis=(b,side)=>{b.put('b3',[0,0,0],X,Z);const h=side==='moon'?'moon':'red';b.sides(1,0,[[h,2],['wheel']],'M');b.sides(-1,0,[1,['wheel']],'M')};
fam('todoterreno','ruedas',{lado:['red','moon'],arriba:['cabina','torreta','sombrilla','toldo','aspas','bandeja','cubos','ala','cruz']},(b,o)=>{
 chassis(b,o.lado);const t=(i,k)=>b.stack([0,H,0],Y,i,k);
 switch(o.arriba){
 case'cabina':t([['cube']],'L');return'Todoterreno';
 case'torreta':t([['cube']],'L');b.stack([H,2*H,0],X,[],'L',{free:.16});return'Tanque';
 case'sombrilla':t([['cube'],['moon',1,90]],'L');return'Coche sombrilla';
 case'aspas':t([['cube'],['thin'],['red',1,45],['red',1,-45]],'L');return'Coche volador';
 case'bandeja':t([['red',1,0]],'S');return'Furgoneta plataforma';
 case'toldo':t([['cube'],['moon',1,0]],'L');return'Coche sombrilla';
 case'cruz':t([['cube'],['yel',0,45],['yel',0,165],['yel',0,285]],'L');return'Coche volador';
 case'cubos':t([['cube'],['thin'],['yel',0,180]],'L');return'Coche patrulla';
 case'ala':t([['cube'],['red',1,90]],'L');return'Coche con alas'}},{roll:1});
fam('tren','ruedas',{lado:['red'],techo:['red0','red90','yel'],chimenea:['fina','ancha'],faro:['','faro']},(b,o)=>{
 chassis(b,o.lado);const r=o.techo==='yel'?['yel',0,180]:['red',1,+o.techo.slice(3)];
 if(o.chimenea==='fina'){b.stack([-1,H,0],Y,[['cube'],r,['thin'],['thin']],'L').stack([1,H,0],Y,[['thin'],['thin']],'S')}
 else b.stack([-1,H,0],Y,[['cube'],['thin'],['thin'],r],'L').stack([1,H,0],Y,[['yel',1,0],['yel',1,180]],'S');
 if(o.faro)b.stack([1.31,0,0],X,[],'S',{free:.16});
 return o.chimenea==='fina'?'Locomotora':'Tren cargado'},{roll:1});
fam('camion','ruedas',{carga:['','red','redatras','yel','toldo','caja'],techo:['','sirena','visera','tabla']},(b,o)=>{
 b.put('b2',[1,.5,0],Y,Z);b.put('cube',[-1,0,0],X,Z);b.sides(1,0,[['red',2],['wheel']],'M').sides(-1,0,[1,['wheel']],'M');
 const c={red:[['thin'],['red',1]],redatras:[['thin'],['red',2]],yel:[['thin'],['yel',0]],toldo:[['cube'],['thin'],['moon',1,90],['thin']],caja:[['cube'],['thin'],['red',1,0],['thin']]}[o.carga];if(c)b.stack([-1,H,0],Y,c,c.length>2?'L':'S');
 const r={sirena:[['thin'],['thin']],visera:[['yel',0,0]],tabla:[['red',1,90]]}[o.techo];if(r)b.stack([1,1.275,0],Y,r,'S');
 if(!c&&!r)return null;
 return o.carga==='toldo'?'Camión con toldo':o.carga?'Camión de reparto':'Tractor'},{roll:1});
fam('grua','ruedas',{lado:['red','moon'],brazo:['r0','r1','rr','ry','cata','catay'],ang:[20,35,50,65],gancho:['','yel','disco']},(b,o)=>{
 chassis(b,o.lado);b.put('b2',[0,H+.775,0],Y,Z);b.stack([0,H,0],nY,[4],'L');b.bolts.pop();
 b.bolts.push({k:'L',p:[0,-H,0],d:Y,nut:false});
 const y=H+1.275,a=o.ang*Math.PI/180,cata=o.brazo.startsWith('cata');
 if(cata){if(o.gancho)return null;const h=o.brazo==='cata'?1:0,k=h?'red':'red';b.stack([0,y,H],Z,[[k,h,180-o.ang]],'S');const d=h?1:2;
  b.stack([-Math.cos(a)*d,y+Math.sin(a)*d,H],Z,[1,h?['thin']:['yel',0,90]],'S',{nut:1});return h?'Catapulta':'Excavadora'}
 const h=o.brazo==='r1'?1:0;b.stack([0,y,H],Z,[['red',h,o.ang]],'S');let r=h?1:2,z=1;
 if(o.brazo==='rr'||o.brazo==='ry'){b.stack([Math.cos(a)*2,y+Math.sin(a)*2,H],Z,[1,[o.brazo==='rr'?'red':'yel',0,o.ang-70]],'S',{nut:1});const L=o.brazo==='rr'?2:1,q=(o.ang-70)*Math.PI/180;
  if(o.gancho)b.stack([Math.cos(a)*2+Math.cos(q)*L,y+Math.sin(a)*2+Math.sin(q)*L,H+T],Z,[1,o.gancho==='yel'?['yel',1,90]:['thin']],'S',{nut:1});return'Excavadora'}
 if(o.gancho)b.stack([Math.cos(a)*r,y+Math.sin(a)*r,H],Z,[1,o.gancho==='yel'?['yel',1,90]:['thin']],'S',{nut:1});return'Grúa'},{roll:1});
fam('avion','aire',{ala:['red','cubo','cubom','cubomr','bi','x'],cola:['yel','yelinc','red','plana'],helice:['red','cruz','inclinada','morro']},(b,o)=>{
 b.put('b3',[0,0,0],X,Z);const t=(i,k)=>b.stack([0,H,0],Y,i,k);
 ({red:()=>t([['red',1,90]],'S'),x:()=>t([['cube'],['red',1,60],['red',1,120]],'L'),cubo:()=>t([['cube'],['red',1,90]],'L'),cubom:()=>t([['cube'],['moon',1,90]],'L'),cubomr:()=>t([['cube'],['moon',1,-90]],'L'),bi:()=>t([['red',1,90],['cube'],['red',1,90]],'L')})[o.ala]();
 b.sides(1,0,[['wheel']],'S');
 if(o.cola==='plana')b.stack([-1,H,0],Y,[['red',1,90]],'M');else b.stack([-1,0,H],Z,[{yel:['yel',0,90],yelinc:['yel',0,120],red:['red',0,110]}[o.cola]],'M');
 b.stack([1.31,0,0],X,{red:[['thick'],['red',1,0]],inclinada:[['thick'],['red',1,60]],cruz:[['thick'],['red',1,0],['red',1,90]],morro:[['thick']]}[o.helice],o.helice==='morro'?'S':'M');
 return o.ala==='bi'?'Biplano':o.ala==='x'?'Libélula':o.helice==='morro'?'Reactor':o.ala[0]==='c'?'Avioneta':'Avión'},{tip:1});
fam('helicoptero','aire',{lado:['moon','red'],rotor:['cruz','alto','tres'],giro:[0,45],cola:['corta','larga','sube','no'],morro:['','morro']},(b,o)=>{
 b.put('b3',[0,0,0],X,Z);const g=o.giro,up=o.cola==='sube'?-20:0,q=up*Math.PI/180;
 b.stack([1,0,-H-T],Z,[[o.lado,2],4,[o.lado,2],['thin']],'L',{nut:1});
 b.stack([-1,0,-H-T],Z,[1,4,1,{corta:['yel',1,0],no:['thin']}[o.cola]||['red',2,up]],'L',{nut:1});
 b.stack([0,H,0],Y,{cruz:[['cube'],['red',1,g],['red',1,g+90]],alto:[['cube'],['thick'],['red',1,g]],tres:[['cube'],['yel',0,g],['yel',0,g+120],['yel',0,g+240]]}[o.rotor],'L');
 if(up||o.cola==='larga')b.stack([-1-2*Math.cos(q),-2*Math.sin(q),H+T],Z,[1,['yel',0,60]],'S',{nut:1});
 if(o.morro)b.stack([1.31,0,0],X,[['thick']],'S');
 return'Helicóptero'});
fam('barco','agua',{popa:['cubos','no'],vela:['red','yel','cruz','bandera','doble','pico'],ang:[35,60,-35],tope:['','cofa','disco']},(b,o)=>{
 b.put('b3',[0,1,0],Y,Z);
 b.sides(0,0,[['moon',1,180]],'S');
 if(o.popa==='cubos')for(const x of[1,-1]){b.stack([x,0,-H-T],Z,[1,['cube'],1,['thin']],'L',{nut:1})}
 const s=(y,i,k='S')=>b.stack([0,y,H],Z,i,k);
 ({red:()=>s(2,[['red',2,o.ang]]),yel:()=>s(2,[['yel',1,o.ang]]),cruz:()=>s(2,[['red',1,o.ang],['red',1,-o.ang]]),bandera:()=>s(2,[['yel',0,0]]),doble:()=>{s(2,[['red',1,0]]);s(1,[['red',1,0]])},pico:()=>s(2,[['red',2,o.ang],['red',0,-o.ang]])})[o.vela]();
 if(['bandera','doble'].includes(o.vela)&&o.ang!==35)return null;
 if(o.tope==='cofa')b.stack([0,2.31,0],Y,[['yel',0,0]],'M');if(o.tope==='disco')b.stack([0,2.31,0],Y,[['thick']],'M');
 return o.vela==='bandera'?'Barco pirata':'Velero'},{tip:1});
fam('molino','figuras',{base:['moon','red'],aspas:['cruz','equis','tres','larga','cuatro'],techo:['','teja','luna','bola']},(b,o)=>{
 b.put('b3',[0,1,0],Y,Z);b.sides(0,0,[[o.base,1]],'S');for(const x of[1,-1])b.stack([x,0,-H-T],Z,[1,['cube'],1,['thin']],'L',{nut:1});
 const a={cruz:[['thin'],['red',1,0],['red',1,90]],equis:[['thin'],['red',1,45],['red',1,135]],tres:[['yel',0,90],['yel',0,210],['yel',0,330]],larga:[['thick'],['red',1,30]],cuatro:[['yel',0,45],['yel',0,165],['yel',0,285]]}[o.aspas];
 b.stack([0,2,H],Z,a,'M');
 const t={teja:[['yel',0,0],['yel',0,180]],luna:[['thin'],['moon',1,90]],bola:[['thick']]}[o.techo];if(t)b.stack([0,2.31,0],Y,t,'S');
 return o.aspas==='tres'||o.aspas==='cuatro'?'Aerogenerador':'Molino'});
fam('animal','animales',{cuerpo:['up','down','red'],patas:['yel','red'],cuello:['b3','b2'],cabeza:['cube','otro'],cola:['','yel','red'],testa:['','cuernos','gorro','cresta']},(b,o)=>{
 const body=o.cuerpo==='red'?['red',2]:['moon',o.cuerpo==='up'?2:0,o.cuerpo==='up'?0:180],leg=o.patas==='yel'?['yel',1,90]:['red',2,90];
 const nh=o.cuello==='b3'?2:1;
 b.put(o.cuello,[1,nh/2,0],Y,Z);
 b.sides(1,0,[['thin'],body,leg],'M');
 b.stack([-1,0,-H-T],nZ,[1,leg],'S',{nut:1});
 if(o.cola)b.stack([-1,0,H+T],Z,[1,leg,o.cola==='yel'?['yel',1,-35]:['red',2,-25],['thin']],'M',{nut:1});else b.stack([-1,0,H+T],Z,[1,leg],'S',{nut:1});
 let hx=1+2*H,otro=o.cuello==='b3'&&o.cabeza==='otro';
 if(o.cabeza==='otro'&&!otro)return null;
 if(otro){b.put('b2',[1+H+.775,nh,0],X,Z);b.bolts.push({k:'L',p:[1-H,nh,0],d:X,nut:false});hx=1+H+1.275}
 else b.stack([1+H,nh,0],X,[['cube']],'M');
 const te={cuernos:[['red',1,65],['red',1,115]],gorro:[['thick']],cresta:[['thin'],['yel',1,0]]}[o.testa];
 if(te)b.stack([hx,nh+H,0],Y,te,'S');
 if(o.testa==='cuernos')return'Reno';
 if(o.cola==='red'&&o.cuerpo!=='red')return'Dinosaurio';
 if(o.patas==='red')return o.cuello==='b3'?'Jirafa':'Potro zancudo';
 if(o.cuello==='b3')return o.cuerpo==='up'?'Camello':'Llama';
 return o.cuerpo==='red'?'Caballo':o.cuerpo==='up'?'Oveja':'Vaca'});
fam('mascota','animales',{patas:['yel','red'],orejas:['','arriba','caidas','atras'],cola:['','pompon','tiesa'],morro:['','ancho','hocico'],lomo:['','caparazon']},(b,o)=>{
 b.put('b3',[0,0,0],X,Z);const leg=o.patas==='yel'?['yel',1,90]:['red',2,90],ek=o.patas==='yel'?'red':'yel',s=o.lomo;
 b.stack([0,0,-H-T],Z,[leg,4,s?['moon',1]:leg,s?leg:['thin']],'L',{nut:1}).stack([-1,0,-H-T],Z,[leg,4,s?1:leg,s?leg:['thin']],'L',{nut:1});
 b.stack([1,H,0],Y,[['cube']],'L');const y=2*H;
 if(o.orejas){const e=ek==='red'?{arriba:['red',0,90],caidas:null,atras:['red',0,130]}:{arriba:['yel',0,90],caidas:['yel',1,75],atras:['yel',0,130]};if(!e[o.orejas])return null;b.sides(1,y,[['thin'],e[o.orejas]],'S')}
 if(o.morro)b.stack([1+H,y,0],X,o.morro==='ancho'?[['thick']]:[['cube']],o.morro==='ancho'?'S':'M');
 if(o.cola==='pompon')b.stack([-1.31,0,0],nX,[['thick']],'S');if(o.cola==='tiesa')b.stack([-1.31,0,0],nX,[],'M',{free:.16});
 if(!o.orejas&&!o.morro)return null;
 return s?'Tortuga':o.orejas==='caidas'?'Perro':o.patas==='yel'&&o.orejas?'Conejo':o.orejas==='arriba'?'Gato':o.orejas?'Burro':'Cerdito'});
fam('robot','figuras',{piernas:['yel','red'],brazos:['abajo','arriba','saluda','abiertos','frente'],largo:['yel','red'],cabeza:['cubo','gorra','helice'],cara:['','nariz'],escudo:['','moon']},(b,o)=>{
 b.put('b3',[0,1,0],Y,Z);const leg=o.piernas==='yel'?['yel',1,90]:['red',2,90];
 b.stack([0,0,-H-T],Z,[leg,4,leg,['thin']],'L',{nut:1});
 const an={abajo:[-80,-80],arriba:[80,80],saluda:[70,-75],abiertos:[20,20],frente:[0,0]}[o.brazos];
 b.sides(0,2,s=>[[o.largo,0,an[s>0?0:1]]],'S');
 const y=2.31;if(o.cabeza==='cubo')b.stack([0,y,0],Y,[['cube']],'M');
 if(o.cabeza==='gorra')b.stack([0,y,0],Y,[['cube'],['thin'],['yel',0,0],['thin']],'L');
 if(o.cabeza==='helice')b.stack([0,y,0],Y,[['cube'],['thin'],['red',1,0],['red',1,90]],'L');
 if(o.cara)b.stack([H,y+H,0],X,[['thick']],'S');
 if(o.escudo){const L=o.largo==='red'?2:1,a=an[0]*Math.PI/180;b.stack([L*Math.cos(a),2+L*Math.sin(a),H],Z,[1,['moon',1,-90]],'S',{nut:1});return'Caballero con escudo'}
 return o.cabeza==='helice'?'Robot volador':o.brazos==='saluda'?'Robot que saluda':'Robot'});
F.forEach(f=>{if(f.id==='robot')f.tip=0});

function make(id,o){const f=F.find(f=>f.id===id);if(!f)return null;const b=new Build(),name=f.make(b,o);if(!name)return null;b.name=name;b.fam=id;b.cat=f.cat;b.o=o;b.res=check(b,f);b.key=id+'|'+Object.values(o).join('|');return b}
function combos(f){let r=[{}];for(const k in f.opts)r=r.flatMap(a=>f.opts[k].map(v=>({...a,[k]:v})));return r}
function all(why){const out=[];for(const f of F)for(const o of combos(f)){const b=make(f.id,o);if(!b)continue;if(b.res.ok){const n=Object.values(b.count).reduce((a,c)=>a+c,0);out.push({id:f.id,o,cat:f.cat,name:b.name,count:b.count,n,key:b.key})}else if(why)why(f.id,b.res.why,o)}return out}
// pasos: un tornillo por paso, empezando por la pieza mas grande y avanzando por lo ya unido
function steps(b){
 const vol=p=>TH[p.k]*OUT[p.k].length&&({b3:9,moon:8,red:6,b2:5}[p.k]||1);
 const placed=new Set(),left=[...b.bolts],off=b.parts.map(()=>null),st=[],GAP=.42;
 let root=b.parts.map((p,i)=>i).sort((a,c)=>vol(b.parts[c])-vol(b.parts[a]))[0];placed.add(root);off[root]=[0,0,0];
 while(left.length){let i=left.findIndex(s=>s.st.some(q=>placed.has(q)));if(i<0)i=0;const s=left.splice(i,1)[0];
  let r=s.st.findIndex(q=>placed.has(q));const nw=[];
  s.st.forEach((q,j)=>{if(off[q]===null){off[q]=add(off[s.st[r]],s.d,(j-r)*GAP)}if(!placed.has(q)){placed.add(q);nw.push(q)}});
  b.parts.forEach((p,w)=>{if(p.k==='wheel'&&!placed.has(w)){const h=s.st.find(q=>b.parts[q].k==='thick'&&len(sub(b.parts[q].p,p.p))<.01);if(h!=null){placed.add(w);off[w]=off[h];nw.push(w)}}});
  s.off=add(off[s.st[0]],s.d,-GAP*(s.free?1:1.15));s.nutOff=add(off[s.st[s.st.length-1]],s.d,GAP);
  st.push({bolt:s,parts:nw})}
 b.off=off;b.root=root;return st}
g.MOTOR={T,H,KINDS,LEN,TH,HOLES,HL,HW,F,make,all,steps,add};
})(typeof window!=='undefined'?window:globalThis);
