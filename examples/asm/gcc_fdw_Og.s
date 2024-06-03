#@ use int.Int
#@ use mach.asm.X86

.text

.global f

f:
/*@ assume 
1000 > to_int rdi > 0 
*/
        movq    $0, %rax
        mov   %rdi, %rbx
.L2:
/*@ invariant 1000 > to_int rdi >= 0 
           /\ to_int rax >= 0
           /\ to_int rax = sum (to_int rdi + 1 ) (to_int rbx) 
*/
        addq    %rdi, %rax
# @ assert to_int rax >= to_int rdi
        subq    $1, %rdi
        jne     .L2
#@ assert to_int rax = sum 1 (to_int rbx) 
        ret

## main:   pushq   %rbx
##         xorq    %rax, %rax
##         popq    %rbx
##         ret

