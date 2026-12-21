\\ Paper 08. Rank bound for the -7 twist over the discriminant 469 cubic.
\\ Run with gp -fq -s 384M verify_cubic_flex.gp
\\ No assertion about a degree-24 class number or fundamental system of
\\ units is used. Only exact ideal identities and local ranks are needed.

default(nbthreads,1);
check24(ok,msg) = if(!ok,error(msg));

\\ The primes above three are principal here. We only need a generator
\\ of each prime, checked by exact equality in the ring of integers.
gen24(b,s) =
{
  my(u=nfbasistoalg(b,bnfisprincipal(b,s,3)[2]));
  check24(idealhnf(b,u)==idealhnf(b,s),"incorrect uniformizer");
  u
}

\\ Unit logs are computed after removing valuations at all places
\\ over 3 simultaneously. At each place the unit modulus is P^(2e+1).
col24(b,S,pi,logs,z) =
{
  my(v=apply(s->idealval(b,z,s),S),a,out);
  a=z/prod(i=1,#S,pi[i]^v[i]);
  check24(denominator(nfalgtobasis(b,a))%3,"nonunit at three");
  out=v;
  for(i=1,#S,
    out=concat(out,Vec(ideallog(b,a,logs[i])))
  );
  Mat(Mod(Col(out),3))
}

\\ At X=a solve Y^2=a^3-d*a^2-10*d^2*a-79*d^3/4 over the cubic
\\ completion. The residue field has order 27. For a unit square r,
\\ r^7 is a square root modulo 3. Hensel's lemma and ideal valuations
\\ verify the accuracy after the final scaling, including at the flex.
point24(b,S,d,t,u,a,k) =
{
  my(r=3^(2*k)*(a^3-d*a^2-10*d^2*a-79*d^3/4), w=r^7, sl, z);
  for(i=1,3,w=w*(3-w^2/r)/2);
  sl=d*(3*u^2-2*u-10)/t;
  z=w/3^k-d*t/2-sl*(a-d*u);
  for(i=1,#S,
    my(s=S[i],e=s[3]);
    check24(idealval(b,w,s)==0 && idealval(b,w^2-r,s)>0,"Hensel lift");
    check24(idealval(b,w^2-r,s)>(k+2)*e+idealval(b,z,s),"cube precision")
  );
  z
}

verify24() =
{
  my(d=-7,f=27*x^8-20008*d*x^6+2898918*d^2*x^4-25937424601*d^4);
  my(F=x^3-x^2-5*x+4, red=polredbest(f/content(f),1), T=red[1]);
  my(parts=polcompositum(F,T,1),p=parts[1],b=bnfinit(p[1],1));
  my(a=p[2],y=p[3],t=subst(lift(red[2]),x,y),z=t^2/d,u,aut,neg,S,pi,logs);
  my(candidate,units,localpts,images,rank);
  check24(#parts==1 && poldegree(b.pol)==24 && polisirreducible(b.pol),"degree 24");
  check24(b.sign==[6,9] && subst(F,x,a)==0 && subst(f,x,t)==0,"generators");
  u=-751/248-9*z/496+2501*z^2/9985162-27*z^3/79881296;
  check24(3*u^4-4*u^3-60*u^2-237*u-21==0 && t^2==d*(4*u^3-4*u^2-40*u-79),
          "tautological flex");
  aut=select(h->subst(lift(red[2]),x,Mod(h,T))==-red[2],nfgaloisconj(T));
  check24(#aut==1,"missing involution");
  neg=subst(aut[1],x,y)+p[4]*a;
  check24(subst(b.pol,x,neg)==0 && subst(lift(t),x,neg)==-t &&
          subst(lift(a),x,neg)==a,"wrong involution");
  S=idealprimedec(b,3);
  check24(vecsort(apply(s->[s[3],s[4]],S))==[[2,3],[3,3],[3,3]],"local degrees");
  pi=apply(s->gen24(b,s),S);
  logs=apply(s->idealstar(b,idealpow(b,s,2*s[3]+1),1),S);
  for(i=1,#S,
    check24(#select(n->n%3,logs[i].cyc)==0,"unit log orders")
  );
  units=b.fu;
  for(i=1,#units,check24(idealhnf(b,units[i])==matid(24),"nonunit"));
  candidate=apply(v->v/subst(lift(v),x,neg),concat(units,pi));
  localpts=[point24(b,S,d,t,u,42,0),point24(b,S,d,t,u,1/(3*a)^2,3),
            point24(b,S,d,t,u,a,0)];
  images=apply(v->col24(b,S,pi,logs,v),concat(candidate,localpts));
  rank=matrank(matconcat(images));
  check24(rank==8,"combined image rank");
  print("D=469, d=-7: combined rank ",rank,", Selmer dimension at most ",7+3-rank)
}

iferr(verify24(),err,print(err);quit(1));
quit(0);
