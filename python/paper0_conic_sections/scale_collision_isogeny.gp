\\ Exact verification of the rational elliptic covers and prime-field specialization.
\\ Run with gp -fq scale_collision_isogeny.gp (tested with PARI/GP 2.13.3).
coverR(t) = (4*t+5)/(5*t+4);
coverS(t) = 2*(8*t^2+11*t+8)/(5*t+4)^2;

checkmaps() = {
  my(t=x^3/b, T=4/(5*t), d=4*b^2/5, X, Yfactor, v2);
  v2 = (b+x^3)*(b+5*x^3/4);
  X = x^2*coverR(t); Yfactor = coverS(t);
  if(v2*Yfactor^2-X^3!=b^2 || deriv(X,x)/Yfactor!=5*x/2,
     error("first degree-five map or its differential failed"));
  if(max(poldegree(numerator(X),x),poldegree(denominator(X),x))!=5,
     error("first abscissa map has unexpected degree"));
  X = d*coverR(T)/x^2; Yfactor = d*coverS(T)/x^3;
  if(v2*Yfactor^2-X^3!=4*b^4/5 || deriv(X,x)/Yfactor!=-5/2,
     error("second degree-five map or its differential failed"));
  if(max(poldegree(numerator(X),x),poldegree(denominator(X),x))!=5,
     error("second abscissa map has unexpected degree"));
  v2 = b^2-x^6;
  if(v2-(-x^2)^3!=b^2 || v2*(b^2/x^3)^2-(b^2/x^2)^3!=-b^4,
     error("degree-two maps failed"));
  print("Verified the four elliptic maps over Q(b), the degree-five covers and their differentials.");
};

\\ Coordinate comparison with Koshelev, section 3.2, after Lemma 5.
\\ Eliminate b via a^3=-25/(2b); divide all ordinates by sqrt(2)*v.
checkprior() = {
  my(b=-25/(2*a^3), z=a*x, t=x^3/b, T=4/(5*t), d=4*b^2/5);
  my(wfactor=25/b, v2=(b+x^3)*(b+5*x^3/4));
  my(X1=x^2*coverR(t), Y1=coverS(t), X2=d*coverR(T)/x^2, Y2=d*coverS(T)/x^3);
  my(Xprime=z^2*(8*z^3-125)/(25*(z^3-10)));
  my(Yprime=wfactor*(16*z^6-275*z^3+2500)/(625*(z^3-10)^2));
  my(X=25*(z^3-8)/(z^2*(2*z^3-25)));
  my(Y=wfactor*(4*z^6-55*z^3+400)/(z^3*(2*z^3-25)^2));
  if(2*wfactor^2*v2 != 5*(2*z^6-45*z^3+250), error("Koshelev source"));
  if(Xprime!=2*a^2*X1/5 || Yprime!=Y1/b, error("Koshelev first cover"));
  if(X!=25*X2/(2*a^2*b^2) || Y!=-5*Y2/(2*b^2), error("Koshelev second cover"));
  print("Verified the coordinate changes to both covers in Koshelev, section 3.2.");
};

checkprime() = {
  my(p = 2^256-2^32-977, b = 7, c = Mod(5,p)/4);
  my(common = ellap(ellinit([0,b^2],p)));
  my(first = ellap(ellinit([0,-b^4],p)));
  my(second = ellap(ellinit([0,4*b^4/5],p)));
  if(p%3!=1 || c^((p-1)/3)!=1 || kronecker(-5,p)!=1 || Mod(7,p)^((p-1)/3)==1,
     error("unexpected splitting conditions at the standard prime"));
  if(Mod(10,p)^((p-1)/3)!=1 || (Mod(25,p)/2)^((p-1)/3)!=1,
     error("Koshelev model should have six rational Weierstrass points here"));
  if(Mod(-7,p)^((p-1)/3)==1 || (Mod(-7,p)/c)^((p-1)/3)==1,
     error("the conic model should have no rational Weierstrass points here"));
  if(first!=second || common+first!=193508920647619669885755136084601127234,
     error("prime-field elliptic counts disagree with the genus-two records"));
  my(e1=kronecker(-1,p), e2=kronecker(lift(c),p));
  my(m1=(p+e1+common+first)/6, m2=(p+e2+common+second)/6);
  if(m1!=m2 || type(m1)!="t_INT" || m1!=19298681539552699237261830834781317975577248931048030618223889857332239299816,
     error("marked mixed-orbit count disagrees with the standard-field data"));
  print("Mixed starting orbits at each scale: ",m1);
  print("Common elliptic trace: ",common);
  print("Trace of each remaining elliptic factor: ",first);
  print("Genus-two trace on both curves: ",common+first);
};
iferr(checkmaps();checkprior();checkprime(), err, print(err);quit(1));
quit
